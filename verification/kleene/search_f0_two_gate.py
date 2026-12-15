"""Find two K3 IG gates for f0 and reject a false preorder-only witness.

Pure Python, no dependency on the original research workspace.  A partial
K3-valued function extends monotonically iff its specified values are ordered
on comparable inputs and opposing T/F sources have no common upper bound.
"""

from itertools import product

P = (0, 2, 1)
points = list(product(range(3), repeat=2))
index = {p: i for i, p in enumerate(points)}
swap = [index[tuple(P[v] for v in p)] for p in points]
f0 = (0, 1, 2, 1, 1, 0, 2, 0, 2)


def le(a, b):
    return a == 0 or a == b


def vec_le(a, b):
    return all(le(x, y) for x, y in zip(a, b))


def compatible(a, b):
    return all(x == 0 or y == 0 or x == y for x, y in zip(a, b))


def extendible(inputs, values):
    ordered = all(
        le(values[i], values[j])
        for i in range(9)
        for j in range(9)
        if vec_le(inputs[i], inputs[j])
    )
    no_common_upper = all(
        not compatible(inputs[i], inputs[j])
        for i in range(9)
        for j in range(9)
        if values[i] == 1 and values[j] == 2
    )
    return ordered and no_common_upper


reps = []
seen = set()
for i in range(1, 9):
    if i not in seen:
        reps.append(i)
        seen.update((i, swap[i]))
functions = []
for values in product(range(3), repeat=len(reps)):
    f = [0] * 9
    for i, v in zip(reps, values):
        f[i] = v
        f[swap[i]] = P[v]
    functions.append(tuple(f))
base = [f for f in functions if all(le(f[i], f[j]) for i in range(9) for j in range(9) if vec_le(points[i], points[j]))]

weak = strong = None
for g1 in base:
    for h1 in base:
        r1 = tuple(h1[i] if g1[i] == 0 else g1[i] for i in range(9))
        inputs2 = [(*p, r1[i]) for i, p in enumerate(points)]
        for g2 in functions:
            if not all(le(g2[i], g2[j]) for i in range(9) for j in range(9) if vec_le(inputs2[i], inputs2[j])):
                continue
            for h2 in functions:
                if not all(le(h2[i], h2[j]) for i in range(9) for j in range(9) if vec_le(inputs2[i], inputs2[j])):
                    continue
                r2 = tuple(h2[i] if g2[i] == 0 else g2[i] for i in range(9))
                inputs3 = [(*p, r1[i], r2[i]) for i, p in enumerate(points)]
                preserves = all(le(f0[i], f0[j]) for i in range(9) for j in range(9) if vec_le(inputs3[i], inputs3[j]))
                if preserves and weak is None:
                    weak = (g1, h1, g2, h2, r1, r2, inputs3)
                if extendible(inputs2, g2) and extendible(inputs2, h2) and extendible(inputs3, f0):
                    strong = (g1, h1, g2, h2, r1, r2, inputs3)
                    break
            if strong is not None:
                break
        if strong is not None:
            break
    if strong is not None:
        break

assert len(functions) == 81 and len(base) == 13
assert weak is not None and strong is not None
assert not extendible(weak[6], f0)
assert extendible(strong[6], f0)
print("equivariant functions:", len(functions), "base monotone:", len(base))
print("first preservation-only witness: g2=", weak[2], "h2=", weak[3])
print("postprocessor extension:", extendible(weak[6], f0))
print("opposing outputs with a common upper:", [
    (i, j, weak[6][i], weak[6][j])
    for i in range(9) for j in range(9)
    if f0[i] == 1 and f0[j] == 2 and compatible(weak[6][i], weak[6][j])
])
print("first circuit-compatible witness:")
for name, value in zip(("g1", "h1", "g2", "h2", "r1", "r2"), strong[:6]):
    print(name, value)
