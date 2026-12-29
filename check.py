"""Independent integer tests for the paper. No inputs or auxiliary modules."""
from itertools import permutations


def image(s):
    k = s.bit_count()
    if k == 1:
        return 16 if s & 20 else 8
    if k == 2:
        return {10: 12, 20: 20}.get(s, 24)
    if k == 3:
        return {7: 25, 25: 26}.get(s, 28)
    if k == 4:
        return 30 if (s & 25) == 25 else 29
    return s


def bits(s):
    return [1 << i for i in range(8) if s & (1 << i)]


A, B, C, D = 3, 12, 48, 192
left = [A | B, A | C, A | D, B | C, B | D]
right = [A, B, C | D, A | B | C, A | B | D]
rank = [3 if x in left else min(4, x.bit_count()) for x in range(256)]
for s in range(32):
    assert image(s).bit_count() == s.bit_count()
    for t in range(32):
        if s & t == s:
            assert image(s) & image(t) == image(s)
for b in bits(255):
    src, dst = [sum(1 << i for i, x in enumerate(row) if x & b)
                for row in (left, right)]
    assert image(src) == dst
assert [sum(rank[x] for x in row) for row in (left, right)] == [15, 16]
# A worker in overlapping blocks need not be available on the entire image.
strict = 0
for t in range(16):
    x = sum(b for k, b in enumerate([A, B, C, D]) if t & (1 << k))
    src, dst = [sum(1 << i for i, y in enumerate(row) if x & y)
                for row in (left, right)]
    assert image(src) & dst == dst
    strict += image(src) != dst
assert strict > 0
print("32 masks, 8 supports, 16 overlap patterns, Ingleton sums 15 and 16")

moves = pairs = 0
for x in range(256):
    for i in bits(255 ^ x):
        assert 0 <= rank[x | i] - rank[x] <= 1
    for y in range(256):
        rows, cols = bits(x & ~y), bits(y & ~x)
        for i in rows:
            assert any(rank[(x ^ i) | j] + rank[(y ^ j) | i] >= rank[x] + rank[y]
                       for j in [0] + cols)
            moves += 1
        if x.bit_count() == y.bit_count() == rank[x] == rank[y] == 4:
            assert any(all(rank[(x ^ i) | j] == rank[(y ^ j) | i] == 4
                           for i, j in zip(rows, p)) for p in permutations(cols))
            pairs += 1
assert (moves, pairs) == (131072, 4225)
print("Exchange obligations:", moves, "ordered basis pairs:", pairs)

# Dynamic program over occupied jobs, independently of the proposed dual prices.
a = (38, 24, 8, 8)
z = (0, 0, 0, 0)
weights = [a+z, z+a, a+z, z+a]
for job in (0, 1, 4, 5):
    weights.append(tuple(39 if j == job else 0 for j in range(8)))


def optimum(x):
    best = {0: 0}
    for i, row in enumerate(weights):
        if x & (1 << i):
            nxt = best.copy()
            for used, val in best.items():
                for j, reward in enumerate(row):
                    slot = 1 << j
                    if not used & slot:
                        new = used | slot
                        nxt[new] = max(nxt.get(new, 0), val + reward)
            best = nxt
    return max(best.values())


assert optimum(0) == 0
assert optimum(A | 4) == 100 and rank[A | 4] == 3
values = [optimum(s) for s in left + right]
errors = [v - 40 * rank[s] for v, s in zip(values, left + right)]
assert errors == [4]*5 + [-4]*5
print("Assignment optima / 40:", values)
print("Signed errors / 40:", errors)
