"""Reproduce the finite audits and kernel-check the proof dependencies."""
import argparse
from itertools import groupby, pairwise, product
import json
import os
from pathlib import Path
import random
import subprocess
from tempfile import TemporaryDirectory

from collage import Index
from graph import Instance, reduce_vertex_cover

HERE = Path(__file__).resolve().parent


def explicit(rules):
    words = []
    for r in rules:
        op, x = r[:2]
        if op == 'c':
            w = str(x)
        else:
            y = r[2]
            if op == 'p':
                w = words[x]*y
            elif op == 'j':
                w = words[x]+words[y]
            elif op == 'l':
                w = words[x][:y]
            else:
                w = words[x][-y:]
        words.append(w)
    return words


def literal_audit(rules, clean):
    index = Index(rules)
    words = explicit(rules)

    def audit(i, marks, whole, hits):
        w = words[i]
        positions = [j for j, b in enumerate(w) if b == '1']
        assert len(w) == index.length[i] and len(positions) == index.ones[i]
        assert [index.select(i, k) for k in range(index.ones[i])] == positions
        count = 0
        for j in range(len(w)+1):
            assert index.rank(i, j) == count
            count += int(w[j:j+1] == '1')
        assert len(marks)+len(whole)+len(hits) <= i+1
        for good, group in groupby((y-x-1 for x, y in pairwise(positions)), clean):
            run = tuple(group)
            if not good:
                assert set(run) <= marks
                continue
            if len(run) == 1 or len(run) == 4 and len(set(run)) == 4:
                assert run in whole
            if len(run) >= 2:
                assert hits.intersection(run[:4]) and hits.intersection(run[-4:])

    index.charge(clean, audit)
    exact = index.normalize()
    assert len(exact) == len(rules)
    assert Index(exact).matches(words[-1]) and explicit(exact)[-1] == words[-1]
    assert all(r[2] <= len(words[-1])+2*len(rules)+3 for r in exact if r[0] == 'p')
    bounded = index.normalize(keep_strict=True)
    check = Index(bounded)
    assert len(bounded) == len(rules)
    assert check.matches(words[-1]) and explicit(bounded)[-1] == words[-1]
    assert not check.matches(('1' if words[-1][0] == '0' else '0')+words[-1][1:])
    for r, old in zip(bounded, rules):
        if r[0] == 'p':
            assert r[2] <= max(3, len(words[-1])+3*len(rules))
        if r[0] in ('l', 'r'):
            assert (r[2] < check.length[r[1]]) == (old[2] < index.length[old[1]])
    return exact != rules


def exhaustive():
    # Build every small word, all its splits with nonempty children, both
    # directions of every valid cut, and a cube and fifth power.
    cases = 0
    for n in range(1, 10):
        for bits in product(range(2), repeat=n):
            rules = [('c', 0), ('c', 1)]

            def literal(w):
                j = w[0]
                for bit in w[1:]:
                    rules.append(('j', j, bit))
                    j = len(rules)-1
                return j

            x = literal(bits)
            for k in range(1, n):
                rules.append(('j', literal(bits[:k]), literal(bits[k:])))
            for k in range(2, n+1):
                rules.extend([('l', x, k), ('r', x, k)])
            rules.extend([('p', x, 3), ('p', x, 5)])
            for clean in (lambda k: True, lambda k: k % 3 != 1):
                literal_audit(rules, clean)
                cases += 1
    return cases


def mixed(count, seed):
    rng = random.Random(seed)
    changed = 0
    for _ in range(count):
        rules = [('c', 0), ('c', 1), ('j', 1, 0)]
        lengths = [1, 1, 2]
        for i in range(3, 25):
            x = rng.randrange(i) if rng.random() < 0.45 else i-1
            n = lengths[x]
            op = rng.choice('jjppplrlr' if n < 32 else 'lr')
            if op == 'p':
                y = rng.randrange(3, 7)
                size = n*y
            elif op == 'j' or n < 2:
                op = 'j'
                y = rng.randrange(i)
                size = n+lengths[y]
            else:
                size = y = rng.randrange(2, n+1)
            rules.append((op, x, y))
            lengths.append(size)
        mask = rng.randrange(256)
        changed += literal_audit(rules, lambda k: bool(mask & (1 << (k % 8))))
    return dict(seed=seed, grammars=count, changed=changed)


def stress():
    # Both cuts on a shared huge power, with an enormous intermediate
    # suffix cut inside a copy, then a prefix crossing another boundary.
    power = 1 << 4096
    rules = [('c', 0), ('c', 1), ('j', 1, 0), ('p', 2, power),
             ('r', 3, 2*power-3), ('l', 4, 9), ('l', 3, 2*power-1),
             ('r', 6, 8), ('j', 5, 7), ('p', 8, power), ('r', 9, 21),
             ('l', 9, 24), ('j', 10, 11)]
    block = '010101010'+'01010101'
    want = (block*2)[-21:]+(block*2)[:24]
    old = Index(rules)
    bounded = old.normalize()
    new = Index(bounded)
    for idx in (old, new):
        assert idx.matches(want)
        assert [idx.select(12, k) for k in range(want.count('1'))] == [
            j for j, b in enumerate(want) if b == '1']
        idx.charge(lambda k: k <= 3)
    assert explicit(bounded)[-1] == want
    assert max(new.length) < 1000
    for bad in ([], [('c', -1)], [('c', 2)], [('c', 1), ('j', 0, 1)],
                [('c', 1), ('p', 0, 2)], [('c', 1), ('l', 0, 1)],
                [('c', 1), ('r', 0, 3)], [('c', 1), ('r', -1, 2)]):
        try:
            Index(bad)
        except ValueError:
            continue
        raise AssertionError(bad)
    return dict(exponent_bits=power.bit_length(), kept=[r[2] for r in bounded if r[0] == 'p'],
                max_hidden_length_after=max(new.length), output=want)


def interval():
    # One two-sided slice can expose two previously unpaid whole runs.
    rules = [('c', 0), ('c', 1)]

    def join(x, y):
        rules.append(('j', x, y))
        return len(rules)-1

    zeros = [None, 0]
    for _ in range(2, 12):
        zeros.append(join(zeros[-1], 0))

    def bridge(x, gap, y):
        return join(join(x, zeros[gap]), y)

    def five(i):
        left = bridge(bridge(1, i, 1), i+1, 1)
        right = bridge(bridge(1, i+3, 1), i+4, 1)
        return bridge(left, i+2, right)

    root = bridge(five(1), 11, five(6))
    index = Index(rules)
    clean = lambda k: k != 11
    _, whole, _ = index.charge(clean)
    pos = [i for i, b in enumerate(explicit(rules)[root]) if b == '1']
    kept = pos[1:-1]
    gaps = [b-a-1 for a, b in pairwise(kept)]
    required = {tuple(run) for ok, run in groupby(gaps, clean) if ok}
    assert required == {(2, 3, 4, 5), (6, 7, 8, 9)}
    assert required.isdisjoint(whole)
    rules.extend([('l', root, kept[-1]+1), ('r', root+1, kept[-1]-kept[0]+1)])
    after = Index(rules).charge(clean)[1]
    assert required <= after
    return sorted(required)


def graphs():
    checks = {}
    for name, n, edges, cover in [
            ('edge', 2, [(0, 1)], [1]),
            ('star', 4, [(0, 1), (0, 2), (0, 3)], [0]),
            ('triangle', 3, [(0, 1), (0, 2), (1, 2)], [0, 2]),
            ('matching', 4, [(0, 1), (2, 3)], [1, 2])]:
        g = Instance(n, edges)
        assert g.C < g.t
        assert g.threshold(len(cover)-1) < g.t*(g.A+len(cover))-1
        for hidden in (False, True):
            index = Index(g.certificate(cover, hidden))
            assert index.length[-1] <= g.t*(6*n+6*len(edges)+2)*g.Q**2
            recovered = g.recover(index)
            assert all(c == set(cover) if not hidden else set(cover) <= c for c in recovered)
            checks[name+('_cuts' if hidden else '')] = dict(p=g.p, copies=g.t,
                bits=index.length[-1], rules=len(index.rules), min_cover=len(min(recovered, key=len)),
                book=g.C, margin=g.t-g.C)
        a = Instance(n, edges, margin=8)
        assert 2*a.C <= a.t
    data, k = reduce_vertex_cover(0, [], 0)
    assert (''.join(data), k) == ('01', 3)
    data, k = reduce_vertex_cover(3, [(0, 1)], -1)
    assert (''.join(data), k) == ('01', 1)
    data, k = reduce_vertex_cover(8, [(7, 2)], 1)
    g = Instance(2, [(0, 1)])
    assert next(data) == next(g.chunks()) and k == g.threshold(1)
    return checks


def lean():
    modules = {
        15: 'Marker Projection',
        19: 'Cuts Lines Pieces Cover Soundness Library Construction Threshold Numbers Shared Reduction Graph Size',
        20: 'Sync Powers BinaryProjection Hom BinaryReduction Certificate Gap',
        23: 'Bank Ranges Operations Scan Edges Recovery Binary Book Decision Approximation Thin Bounded Witness',
    }
    output = []
    with TemporaryDirectory() as tmp:
        for folder, names in modules.items():
            for name in names.split():
                src = HERE.parent / f'{name}.lean'
                result = subprocess.run(['lean', '+4.36.0', '-DwarningAsError=true',
                    '-o', str(Path(tmp) / (name+'.olean')), src.name], cwd=src.parent,
                    env=dict(os.environ, LEAN_PATH=tmp), capture_output=True, text=True)
                if result.returncode or 'sorry' in result.stdout+result.stderr:
                    raise RuntimeError(result.stdout+result.stderr)
                output.extend(line for line in result.stdout.splitlines() if 'depends on axioms' in line)
    assert len(output) == 11 and all('sorryAx' not in line for line in output)
    return output


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    parser = argparse.ArgumentParser()
    parser.add_argument('--python-only', action='store_true')
    args = parser.parse_args()
    report = dict(stress=stress(), interval=interval(), small_cases=exhaustive(), mixed=mixed(2500, 230023),
                  graphs=graphs())
    if not args.python_only:
        report['lean'] = lean()
    print(json.dumps(report, indent=2, sort_keys=True))
