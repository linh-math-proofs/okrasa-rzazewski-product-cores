#!/usr/bin/env python3
"""Independent pure-Python check of the finite facts behind the 34-vertex counterexample B.

Run: python3 scripts/verify_alt.py
Facts checked:
  (1) M (Groetzsch graph) is symmetric, loopless, triangle-free, radius <= 2 from apex 10,
      and not 3-colourable (exhaustive check over all 3^11 maps).
  (2) B = (K_3 x M) + z (34 vertices, 123 edges) is connected, triangle-free, and not
      3-colourable (exact backtracking).
  (3) Both the non-injective endomorphism F (image size 36) and the idempotent retraction R
      (image size 33, isomorphic to K_3 x M) are valid endomorphisms of K_3 x B.
"""
import itertools

grN = {0: [1, 4, 6, 9], 1: [0, 2, 5, 7], 2: [1, 3, 6, 8], 3: [2, 4, 7, 9], 4: [3, 0, 8, 5],
       5: [1, 4, 10], 6: [0, 2, 10], 7: [1, 3, 10], 8: [2, 4, 10], 9: [3, 0, 10], 10: [5, 6, 7, 8, 9]}
adj = lambda x, y: y in grN[x]
V = range(11)
assert all(adj(y, x) for x in V for y in grN[x]) and not any(adj(x, x) for x in V)
assert not any(adj(x, y) and adj(y, z) and adj(x, z) for x in V for y in V for z in V)
assert all(x == 10 or adj(10, x) or any(adj(10, y) and adj(y, x) for y in V) for x in V)
E = [(x, y) for x in V for y in grN[x] if x < y]
assert len(E) == 20
assert not any(all(f[x] != f[y] for x, y in E) for f in itertools.product(range(3), repeat=11))
print("M: symmetric, loopless, triangle-free, radius<=2 from apex, not 3-colourable (177147 maps): OK")

Z = None
BV = [Z] + [(i, h) for i in range(3) for h in V]
def badj(p, q):
    if p is Z and q is Z: return False
    if p is Z: return q[1] == 10
    if q is Z: return p[1] == 10
    return p[0] != q[0] and adj(p[1], q[1])

col = lambda i, p: Z if p is Z else (i, p[1])
prod = [(i, p) for i in range(3) for p in BV]
padj = lambda a, b: a[0] != b[0] and badj(a[1], b[1])

F = {a: (a[0], col(a[0], a[1])) for a in prod}
assert all(padj(F[a], F[b]) for a in prod for b in prod if padj(a, b))
assert len(set(F.values())) == 36
print("F endomorphism of K_3 x B: OK; |image| = 36 of 102")

# Idempotent retraction R onto the 33-vertex copy {(i, (i, h))} of K_3 x M
# Map (i, Z) -> (i, (i, 5)) since 5 is adjacent to 10 in M (and Z is adjacent only to (j, 10)).
R = {a: (a[0], (a[0], 5) if a[1] is Z else (a[0], a[1][1])) for a in prod}
assert all(padj(R[a], R[b]) for a in prod for b in prod if padj(a, b))
assert all(R[R[a]] == R[a] for a in prod)
assert len(set(R.values())) == 33
print("R idempotent retraction of K_3 x B onto K_3 x M: OK; |image| = 33 of 102")

edges_B = [(p, q) for idx, p in enumerate(BV) for q in BV[idx+1:] if badj(p, q)]
assert len(edges_B) == 123
assert not any(badj(p, q) and badj(q, r) and badj(p, r) for p in BV for q in BV for r in BV)
seen, st = {Z}, [Z]
while st:
    p = st.pop()
    for q in BV:
        if badj(p, q) and q not in seen:
            seen.add(q); st.append(q)
assert len(seen) == 34
nb = {p: [q for q in BV if badj(p, q)] for p in BV}
order = sorted(BV, key=lambda p: (p is not Z, p[1] if p is not Z else -1, p[0] if p is not Z else -1))
def bt(k, c):
    if k == len(order): return True
    p = order[k]
    for x in range(3):
        if all(c.get(q) != x for q in nb[p]):
            c[p] = x
            if bt(k + 1, c): return True
            del c[p]
    return False
assert not bt(0, {})
print("B: 34 vertices, 123 edges, triangle-free, connected, not 3-colourable (backtracking): OK")
