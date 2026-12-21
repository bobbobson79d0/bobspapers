"""DCC binary collage systems. No routine here expands a hidden string.

Rules are ('c', bit), ('j', left, right), ('p', base, exponent),
('l', base, prefix_length), ('r', base, suffix_length). All indices are
zero based, including positions in expansions and ranks in select().
"""
from bisect import bisect_left
from itertools import takewhile


class Index:
    def __init__(self, rules):
        if not rules:
            raise ValueError('empty grammar')
        self.rules = rules
        self.length = []
        self.ones = []
        self.skipped = []
        for i, rule in enumerate(rules):
            if (not rule or rule[0] not in ('c', 'j', 'p', 'l', 'r')
                    or len(rule) != (2 if rule[0] == 'c' else 3)
                    or any(type(v) is not int for v in rule[1:])):
                raise ValueError('bad rule')
            op, x = rule[:2]
            skip = 0
            if op == 'c':
                if x not in (0, 1):
                    raise ValueError('not binary')
                size, count = 1, x
            else:
                y = rule[2]
                if not 0 <= x < i or (op == 'j' and not 0 <= y < i):
                    raise ValueError('bad reference')
                n = self.length[x]
                if op == 'j':
                    size, count = n + self.length[y], self.ones[x] + self.ones[y]
                elif op == 'p':
                    if y < 3:
                        raise ValueError('small exponent')
                    size, count = n*y, self.ones[x]*y
                else:
                    if not 2 <= y <= n:
                        raise ValueError('bad truncation length')
                    size = y
                    if op == 'l':
                        count = self.rank(x, y)
                    else:
                        skip = self.rank(x, n-y)
                        count = self.ones[x] - skip
            self.length.append(size)
            self.ones.append(count)
            self.skipped.append(skip)

    def rank(self, i, stop):
        """Number of ones in [0, stop). Descend into at most one child."""
        if not 0 <= stop <= self.length[i]:
            raise IndexError(stop)
        total = 0
        while 0 < stop < self.length[i]:
            op, x, y = self.rules[i]
            n = self.length[x]
            if op == 'j' and stop > n:
                total += self.ones[x]
                i, stop = y, stop-n
                continue
            if op == 'p':
                copies, stop = divmod(stop, n)
                total += copies*self.ones[x]
            if op == 'r':
                total -= self.skipped[i]
                stop += n-y
            i = x
        return total + (self.ones[i] if stop else 0)

    def select(self, i, k):
        """Position of the k-th one."""
        if not 0 <= k < self.ones[i]:
            raise IndexError(k)
        offset = 0
        while self.rules[i][0] != 'c':
            op, x, y = self.rules[i]
            if op == 'j' and k >= self.ones[x]:
                offset += self.length[x]
                k -= self.ones[x]
                i = y
                continue
            if op == 'p':
                copies, k = divmod(k, self.ones[x])
                offset += copies*self.length[x]
            if op == 'r':
                offset -= self.length[x]-y
                k += self.skipped[i]
            i = x
        return offset

    def matches(self, text):
        root = len(self.rules)-1
        return (len(text) == self.length[root]
                and all(b in '01' and int(b) == self.rank(root, k+1)-self.rank(root, k)
                        for k, b in enumerate(text)))

    def normalize(self, keep_strict=False):
        """Protect two positions per cut, optionally also one lost position."""
        keep = {i: set() for i, r in enumerate(self.rules) if r[0] == 'p'}

        def follow(i, pos):
            while self.rules[i][0] != 'c':
                op, x, y = self.rules[i]
                n = self.length[x]
                if op == 'j' and pos >= n:
                    i, pos = y, pos-n
                    continue
                if op == 'p':
                    copy, pos = divmod(pos, n)
                    keep[i].add(copy)
                if op == 'r':
                    pos += n-y
                i = x

        for pos in range(self.length[-1]):
            follow(len(self.rules)-1, pos)
        for i, r in enumerate(self.rules):
            if r[0] in ('l', 'r'):
                follow(i, 0)
                follow(i, 1)
                # Preserve strictness too, if the original cut was proper.
                if keep_strict and r[2] < self.length[r[1]]:
                    follow(r[1], r[2] if r[0] == 'l' else 0)
        kept = {}
        for i, copies in keep.items():
            for j in range(3):
                if len(copies) < 3:
                    copies.add(j)
            kept[i] = sorted(copies)

        new_size, skipped, result = [], {}, []

        def survivors(i, stop):
            """Rank of an old boundary in the shortened expansion."""
            total = 0
            while 0 < stop < self.length[i]:
                op, x, y = self.rules[i]
                n = self.length[x]
                if op == 'j' and stop > n:
                    total += new_size[x]
                    i, stop = y, stop-n
                    continue
                if op == 'p':
                    q, stop = divmod(stop, n)
                    at = bisect_left(kept[i], q)
                    total += at*new_size[x]
                    if at == len(kept[i]) or kept[i][at] != q:
                        return total
                if op == 'r':
                    total -= skipped[i]
                    stop += n-y
                i = x
            return total + (new_size[i] if stop else 0)

        for i, r in enumerate(self.rules):
            op, x = r[:2]
            if op == 'c':
                size = 1
            elif op == 'j':
                size = new_size[x]+new_size[r[2]]
            elif op == 'p':
                r = (op, x, len(kept[i]))
                size = new_size[x]*r[2]
            else:
                if op == 'l':
                    size = survivors(x, r[2])
                else:
                    skipped[i] = survivors(x, self.length[x]-r[2])
                    size = new_size[x]-skipped[i]
                r = (op, x, size)
            result.append(r)
            new_size.append(size)
        return result

    def end_run(self, i, first, clean):
        """Inspect at most five labels from the requested end, inward."""
        count = self.ones[i]
        if count < 2:
            return []
        step = 1 if first else -1
        start = 0 if first else count-1

        def gaps():
            pos = self.select(i, start)
            for d in range(1, min(6, count)):
                other = self.select(i, start+step*d)
                yield abs(other-pos)-1
                pos = other
        return list(takewhile(clean, gaps()))

    def charge(self, clean, audit=None):
        """A label is the raw gap length, enough to decode both IDs."""
        marks, whole, hits = set(), set(), set()

        def pay(run, hit):
            if len(run) == 1 or (len(run) == 4 and len(set(run)) == 4):
                whole.add(tuple(run))
            elif run:
                hits.add(hit)

        for i, rule in enumerate(self.rules):
            op = rule[0]
            if op in ('j', 'p'):
                x = rule[1]
                y = x if op == 'p' else rule[2]
                if self.ones[x] and self.ones[y]:
                    c = self.length[x]-1-self.select(x, self.ones[x]-1)+self.select(y, 0)
                    if not clean(c):
                        marks.add(c)
                    elif op == 'p' and self.ones[x] == 1:
                        # At least two equal bridges, even with no base gaps.
                        hits.add(c)
                    else:
                        left = self.end_run(x, False, clean)
                        right = self.end_run(y, True, clean)
                        pay(left[::-1]+[c]+right, c)
            if op in ('l', 'r'):
                run = self.end_run(i, op == 'r', clean)
                if run:
                    pay(run if op == 'r' else run[::-1], run[0])
            if audit:
                audit(i, marks, whole, hits)
        return marks, whole, hits
