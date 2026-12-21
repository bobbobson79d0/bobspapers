"""Binary reduction and cover recovery for loop-free, nontrivial graphs."""
from itertools import chain, pairwise
from math import isqrt


class Instance:
    def __init__(self, n, edges, margin=4):
        edges = tuple(edges)
        if (not edges or len(set(edges)) != len(edges)
                or any(not 0 <= u < v < n for u, v in edges)
                or {x for e in edges for x in e} != set(range(n))
                or margin not in (4, 8)):
            raise ValueError('expected an active simple graph with u < v and margin 4 or 8')
        self.n, self.edges = n, edges
        m = len(edges)
        self.N = 2*n+m
        self.q = 1+n+self.N
        self.A = 3*self.N+2
        lower = margin*(self.q+2)
        self.p = next(p for p in range(lower, 2*lower)
                      if all(p % d for d in range(2, isqrt(p)+1)))
        self.t, self.Q = self.p**2, self.p*(self.q+2)
        self.C = 4*self.Q-3

    def threshold(self, k):
        return self.t*(self.A+k)-1+self.C

    def blocks(self):
        # Same order as Round19.Graph.alphabet, with reversed separators.
        for a in range(self.p):
            for d in range(self.p):
                pts = [x*self.p+(a*x+d) % self.p for x in range(self.q)]
                vertices = pts[self.N+1:]
                rows = [(d, v) for v in vertices] + [(v, d) for v in vertices]
                rows.extend((d, vertices[u], d, vertices[v], d) for u, v in self.edges)
                block = [self.q*self.p+a]
                for i, row in enumerate(rows):
                    block.extend(row)
                    block.append(pts[self.N-i])
                block.append((self.q+1)*self.p+d)
                yield block

    def chunks(self):
        """The explicit target as a stream. Only one codeword in memory."""
        for block in self.blocks():
            for i in block:
                yield '0'*i + '1' + '0'*(self.Q*i)

    def verify_text(self, index):
        """Exact equality by length and every marker, including the ends."""
        root = len(index.rules)-1
        count = self.t*(6*self.n+6*len(self.edges)+2)
        if index.ones[root] != count:
            return False
        pos = 0
        for k, x in enumerate(chain.from_iterable(self.blocks())):
            if index.select(root, k) != pos+x:
                return False
            pos += 1+(self.Q+1)*x
        return index.length[root] == pos

    def clean(self, value):
        x, y = divmod(value, self.Q)
        a, b = x//self.p, y//self.p
        return (a == 0 or self.N < a < self.q) and (b == 0 or self.N < b < self.q)

    def recover(self, index):
        """Check the target, recover every cover and audit all three counts."""
        if not self.verify_text(index):
            raise ValueError('wrong target')
        marks, whole, hits = index.charge(self.clean)
        assert len(marks)+len(whole)+len(hits) <= len(index.rules)
        seen_marks, seen_rows, seen_hits, covers = set(), set(), set(), []
        prev = None
        for block in self.blocks():
            if prev is not None:
                seen_marks.add(prev*self.Q+block[0])
            prev = block[-1]
            labels = [x*self.Q+y for x, y in pairwise(block)]
            seen_marks.update(x for x in labels if not self.clean(x))
            cover = set()
            j = 1
            for i in range(self.N):
                size = 1 if i < 2*self.n else 4
                row = tuple(labels[j:j+size])
                seen_rows.add(row)
                assert row in whole and len(set(row)) == size
                if size == 1 and row[0] in hits:
                    assert row[0] not in seen_hits
                    seen_hits.add(row[0])
                    cover.add(i % self.n)
                if size == 4:
                    assert hits.intersection(row)
                j += size+2
            assert j == len(labels)
            assert all(u in cover or v in cover for u, v in self.edges)
            covers.append(cover)
        assert len(seen_marks) == self.t*(2*self.N+2)-1 and seen_marks <= marks
        assert len(seen_rows) == self.t*self.N and seen_rows <= whole
        assert sum(map(len, covers))+self.t*self.A <= len(index.rules)+1
        return covers

    def certificate(self, cover, hidden=False):
        """Upper witness or a competitor using two cuts of one power per copy."""
        cover = sorted(set(cover))
        if (any(not 0 <= v < self.n for v in cover)
                or any(u not in cover and v not in cover for u, v in self.edges)):
            raise ValueError('expected a vertex cover')
        rules, length = [('c', 0), ('c', 1)], [1, 1]

        def add(op, x, y):
            rules.append((op, x, y))
            length.append(length[x]+length[y] if op == 'j'
                          else length[x]*y if op == 'p' else y)
            return len(rules)-1

        def join(x, y):
            return add('j', x, y)

        def combine(parts):
            while len(parts) > 1:
                parts = ([join(x, y) for x, y in zip(parts[::2], parts[1::2])]
                         + (parts[-1:] if len(parts) % 2 else []))
            return parts[0]

        zeros = [None, 0]
        for _ in range(2, self.Q+1):
            zeros.append(join(zeros[-1], 0))
        multiples = [None, zeros[-1]]
        for _ in range(2, self.Q):
            multiples.append(join(multiples[-1], zeros[-1]))
        book = [1]+[join(join(zeros[i], 1), multiples[i]) for i in range(1, self.Q)]
        assert len(rules) == self.C
        roots = []
        for l, block in enumerate(self.blocks()):
            ids = [book[i] for i in block]
            n = self.n
            rows = [join(ids[j], ids[j+1]) for j in range(1, 1+6*n, 3)]
            triple = {v: join(rows[v], ids[1]) for v in cover}
            for u, v in self.edges:
                rows.append(join(triple[u], rows[n+v]) if u in triple
                            else join(rows[u], triple[v]))
            if hidden:
                # The cut boundaries lie inside a zero run. Join two edges
                # (one edge and one pair for K2) across an extra zero.
                x, y = rows[-2:]
                body = join(join(x, 0), y)
                repeat = add('p', body, 1 << (512 if l == 0 else 2))
                rows[-2:] = [add('l', repeat, length[x]), add('r', repeat, length[y])]
            parts = [ids[0]]
            pos = 1
            for i, row in enumerate(rows):
                pos += 2 if i < 2*n else 5
                parts.extend([row, ids[pos]])
                pos += 1
            assert pos == len(ids)-1
            roots.append(combine(parts+[ids[-1]]))
        root = combine(roots)
        assert root == len(rules)-1
        assert len(rules) == self.threshold(len(cover))+(5*self.t if hidden else 0)
        return rules


def reduce_vertex_cover(vertices, edges, k):
    """Return a binary text iterator and an integer budget, including trivial cases."""
    pairs = sorted((min(u, v), max(u, v)) for u, v in edges)
    if (vertices < 0 or len(set(pairs)) < len(pairs)
            or any(not 0 <= u < v < vertices for u, v in pairs)):
        raise ValueError('bad graph')
    active = sorted({v for e in pairs for v in e})
    if k < 0 or k >= len(active):
        return iter(['01']), 1 if k < 0 else 3
    rank = {v: i for i, v in enumerate(active)}
    graph = Instance(len(active), [(rank[u], rank[v]) for u, v in pairs])
    return graph.chunks(), graph.threshold(k)
