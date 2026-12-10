"""Exact checks of every combinatorial / symmetry fact the reduction uses."""
from geom import *
from collections import Counter
assert selftest()
print("E:", len(E), "points,", len(lines), "lines,", sum(sgn), "negative; off-points:", len(off))
lineset = {L: i for i, L in enumerate(lines)}
def section(p): return [i for i, L in enumerate(lines) if all(not B(v, p) for v in L)]
secs = {p: section(p) for p in off}
cov = Counter(i for p in off for i in secs[p])
print("section sizes:", Counter(len(s) for s in secs.values()), "| each line in sections:", Counter(cov.values()))
# F1: every transvection t_r (r off E) is a sign-consistent automorphism of E
def check_auto(r):
    perm, tau = transvection(r)
    assert sorted(perm.values()) == E
    for i, L in enumerate(lines):
        L2 = tuple(sorted(perm[v] for v in L)); j = lineset[L2]
        assert sgn[j] == sgn[i] ^ tau[L[0]] ^ tau[L[1]] ^ tau[L[2]]
    return perm
T = {r: check_auto(r) for r in off}
print("all", len(T), "transvections t_r (r off E) are sign-consistent automorphisms of E")
# t_r maps section(p) to section(t_r p) where t_r acts on F2^8 by v -> v + B(v,r) r
tr = lambda r, v: v ^ (r if B(v, r) else 0)
p0 = 1  # X on qubit 0
assert p0 in secs
orb, fr = {p0}, [p0]
while fr:
    p = fr.pop(); 
    for r in off:
        q = tr(r, p)
        if q not in orb: orb.add(q); fr.append(q)
print("orbit of p0 under transvections:", len(orb), "of", len(off))
# action check: t_r(section(p)) == section(t_r p) as line sets (for all r,p is implied by t_r preserving B; spot-verify all r for p0)
for r in off:
    img = sorted(lineset[tuple(sorted(T[r][v] for v in lines[i]))] for i in secs[p0])
    assert img == sorted(secs[tr(r, p0)])
S0 = secs[p0]; S0pts = sorted({v for i in S0 for v in lines[i]})
print("S0:", len(S0pts), "points,", len(S0), "lines")
# hyperplanes of S0: H_u = lines of S0 inside u-perp, u in S0 points
hyp = {u: [i for i in S0 if all(not B(v, u) for v in lines[i])] for u in S0pts}
c2 = Counter(i for u in hyp for i in hyp[u])
print("hyperplane sizes:", Counter(len(h) for h in hyp.values()), "| each S0 line in hyperplanes:", Counter(c2.values()))
# stabiliser of p0: transvections with r off E, B(r,p0)=0 fix p0; orbit on S0 points
stab = [r for r in off if not B(r, p0)]
u0 = S0pts[0]; orb2, fr = {u0}, [u0]
while fr:
    u = fr.pop()
    for r in stab:
        w = tr(r, u)
        if w not in orb2: orb2.add(w); fr.append(w)
print(len(stab), "transvections fix p0; their orbit on S0 points:", len(orb2), "of", len(S0pts))
import json
json.dump({"E": E, "lines": lines, "sgn": sgn, "S0": S0, "H0": hyp[u0], "p0": p0, "u0": u0}, open("instance.json", "w"))
print("averaging: 40*314 =", 40*314, "< 136*93 =", 136*93, "; 15*92 =", 15*92, "< 63*22 =", 63*22)
