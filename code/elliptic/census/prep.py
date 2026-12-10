"""Ordering for the two-level census. Positions 0..30 = H0 = S0 ∩ u0-perp (positions 0..5 = H-frame),
position 31 = r0 (7th frame point, off H0), 32..62 = the rest.  Exact checks as in census_prep.py, plus:
H-frame separates the 64 restrictions Γ|H; r0 separates the 2 gauge functions vanishing on H;
each S0 line not in H0 has exactly one point in H0."""
import json
from geom import *
I = json.load(open("instance.json")); p0, u0 = I["p0"], I["u0"]
S0lines = [tuple(lines[i]) for i in I["S0"]]; S0sgn = [sgn[i] for i in I["S0"]]
pts = sorted({v for L in S0lines for v in L})
H = [v for v in pts if not B(v, u0)]; assert len(H) == 31 and u0 in H
dot = lambda a, v: pc(a & v) & 1
gauge = sorted({tuple(dot(a, v) for v in pts) for a in range(256)}); assert len(gauge) == 128
pi = {v: i for i, v in enumerate(pts)}; Hi = [pi[v] for v in H]
gH = {tuple(g[i] for i in Hi) for g in gauge}; assert len(gH) == 64
hframe = []
for i in Hi:
    if len({tuple(g[j] for j in hframe + [i]) for g in gH and gauge}) > len({tuple(g[j] for j in hframe) for g in gauge}): hframe.append(i)
    if len(hframe) == 6: break
assert len({tuple(g[j] for j in hframe) for g in gauge}) == 64
van = [g for g in gauge if all(g[i] == 0 for i in Hi)]; assert len(van) == 2
r0 = next(i for i in range(63) if i not in Hi and van[0][i] != van[1][i])
order = hframe + [i for i in Hi if i not in hframe] + [r0] + [i for i in range(63) if i not in Hi and i != r0]
assert len(order) == 63 and len(set(order)) == 63
P = [pts[o] for o in order]; newid = {v: i for i, v in enumerate(P)}
Lnew = [tuple(sorted(newid[v] for v in L)) for L in S0lines]
for L in Lnew: assert sum(j < 31 for j in L) in (1, 3)
gset = sorted({tuple(g[o] for o in order) for g in gauge})
gens = []
for r in off:
    if B(r, p0): continue
    perm, tau = transvection(r)
    pm = [newid[perm[v]] for v in P]; tw = [tau[v] for v in P]
    lset = dict(zip(Lnew, S0sgn))
    for L, s in zip(Lnew, S0sgn):
        assert lset[tuple(sorted(pm[j] for j in L))] == s ^ tw[L[0]] ^ tw[L[1]] ^ tw[L[2]]
    for g in gset:
        img = [0] * 63
        for j in range(63): img[pm[j]] = g[j]
        assert tuple(img) in set(gset)
    gens.append((r, pm, tw))
with open("s0b.txt", "w") as f:
    f.write(f"{len(Lnew)}\n"); [f.write(f"{a} {b} {c} {s}\n") for (a, b, c), s in zip(Lnew, S0sgn)]
    f.write("128\n"); [f.write(" ".join(map(str, g)) + "\n") for g in gset]
    f.write(f"{len(gens)}\n"); [f.write(f"{int(not B(r, u0))} " + " ".join(map(str, pm)) + " " + " ".join(map(str, tw)) + "\n") for r, pm, tw in gens]
json.dump({"P": P}, open("s0b_points.json", "w"))
print("H lines:", sum(max(L) < 31 for L in Lnew), "| generators fixing u0:", sum(1 for r, _, _ in gens if not B(r, u0)), "of", len(gens))
