"""Completion bounds for the 42 census representatives.
F(s,X) = 378 - X^T Lam X / 4 over X in {+-1}^56.  Bounds: (a) eigenvalue 378 - 14*lmax; (b) max-cut SDP (numeric, Clarabel).
A local search gives a completion and so an upper bound on F.  If it reaches n + F = 315 the carrier is tight and the
target of the certificate is F >= 315 - n; otherwise the target is F >= 316 - n."""
import json, sys, numpy as np, warnings; warnings.filterwarnings("ignore")
from geom import *
P = json.load(open("s0b_points.json"))["P"]; Sset = set(P)
O = [v for v in E if v not in Sset]; oi = {v: i for i, v in enumerate(O)}
outl = [(L, s) for L, s in zip(lines, sgn) if sum(v in Sset for v in L) == 1]; assert len(outl) == 756 and len(O) == 56
pos = {v: j for j, v in enumerate(P)}
def Lam(rep):
    M = np.zeros((56, 56))
    for L, s in outl:
        w = next(v for v in L if v in Sset); a, b = (oi[v] for v in L if v not in Sset)
        wt = (-1) ** (s ^ ((rep >> pos[w]) & 1)); M[a, b] += wt; M[b, a] += wt
    return M
reps = [tuple(map(int, l.split())) for l in open("level3_reps.txt")]
rng = np.random.default_rng(0)
def completion(M, tries=2000):
    """Greedy single flips from random starts; returns (violated outside lines, X)."""
    best, bx = None, None
    for _ in range(tries):
        x = rng.choice([-1, 1], 56)
        while True:
            g = x * (M @ x)              # flipping i changes X^T M X by -4 g_i
            i = int(np.argmin(g))
            if g[i] >= 0: break
            x[i] = -x[i]
        v = int(round(378 - x @ M @ x / 4))
        if best is None or v < best: best, bx = v, x.copy()
    return best, bx
res = []
for rep, n, size in sorted(reps, key=lambda t: t[1]):
    M = Lam(rep); fub, xub = completion(M)
    need = 315 - n if n + fub == 315 else 316 - n
    eig = 378 - 14 * np.linalg.eigvalsh(M)[-1]
    res.append(dict(rep=rep, n=n, size=size, need=need, eig=eig, M=M, fub=fub, xub=[int(t) for t in xub]))
    print(f"n={n:3d} size={size:8d} completion found with F={fub}, need F>={need}  eig bound {eig:8.3f}  {'OK' if np.ceil(eig - 1e-9) >= need else 'needs SDP'}", flush=True)
import pickle; pickle.dump(res, open("level4.pkl", "wb"))
