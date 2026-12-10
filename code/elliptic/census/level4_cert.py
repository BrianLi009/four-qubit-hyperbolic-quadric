"""Exact certificates. For X in {+-1}^56 and triangle forms t=(a,b,c,s1,s2,s3): X^T T_t X = 2(s1XaXb+s2XbXc+s3XaXc) >= -2.
If A = D - M - sum_t u_t T_t is positive definite (u_t >= 0, D diagonal), then X^T M X <= tr D + 2 sum u_t =: Bd, so
F >= 378 - Bd/4.  D, u rational; positive definiteness checked exactly by fraction-free (Bareiss) elimination."""
import pickle, json, numpy as np, cvxpy as cp, warnings; warnings.filterwarnings("ignore")
import logging; logging.disable(logging.WARNING)
from fractions import Fraction as Fr
from math import ceil
res = pickle.load(open("level4.pkl", "rb"))
def Tmat(t):
    a, b, c, s1, s2, s3 = t; T = np.zeros((56, 56))
    for (i, j, s) in ((a, b, s1), (b, c, s2), (a, c, s3)): T[i, j] += s; T[j, i] += s
    return T
def bareiss_pd(A):  # A: list of lists of ints, symmetric; PD iff all leading principal minors > 0
    n = len(A); A = [row[:] for row in A]; prev = 1
    for k in range(n):
        if A[k][k] <= 0: return False
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return True
DEN = 10**6
certs = []
for k, r in enumerate(res):
    M = r["M"]; cuts = r.get("cuts", []) if r["method"] == "tri" else []
    u = np.zeros(len(cuts))
    if cuts:   # triangle duals
        Y = cp.Variable((56, 56), symmetric=True)
        tc = [s1 * Y[a, b] + s2 * Y[b, c] + s3 * Y[a, c] >= -1 for (a, b, c, s1, s2, s3) in cuts]
        cp.Problem(cp.Maximize(cp.trace(M @ Y) / 4), [cp.diag(Y) == 1, Y >> 0] + tc).solve(solver="CLARABEL")
        u = np.maximum(0, np.array([2 * float(c.dual_value) for c in tc]))
    N = M + sum((ui * Tmat(t) for ui, t in zip(u, cuts) if ui > 1e-9), np.zeros((56, 56)))
    if r["method"] == "eig":
        d = np.full(56, np.linalg.eigvalsh(N)[-1])
    else:
        dv = cp.Variable(56); cp.Problem(cp.Minimize(cp.sum(dv)), [cp.diag(dv) - N >> 0]).solve(solver="CLARABEL"); d = dv.value
    # repair: shift to strict PD margin, round u down / d up to rationals
    uq = [Fr(int(np.floor(x * DEN)), DEN) for x in u]
    Nq = [[Fr(int(round(M[i, j]))) for j in range(56)] for i in range(56)]
    for uqi, t in zip(uq, cuts):
        if uqi == 0: continue
        a, b, c, s1, s2, s3 = t
        for (i, j, s) in ((a, b, s1), (b, c, s2), (a, c, s3)): Nq[i][j] += uqi * s; Nq[j][i] += uqi * s
    Nf = np.array([[float(x) for x in row] for row in Nq])
    lmin = np.linalg.eigvalsh(np.diag(d) - Nf)[0]
    shift = max(0.0, -lmin) + 1e-5
    dq = [Fr(int(np.ceil((x + shift) * DEN)), DEN) for x in d]
    A = [[(dq[i] if i == j else 0) - Nq[i][j] for j in range(56)] for i in range(56)]
    den = 1
    for row in A:
        for x in row: den = den * x.denominator // __import__("math").gcd(den, x.denominator)
    Ai = [[int(x * den) for x in row] for row in A]
    pd = bareiss_pd(Ai)
    Bd = sum(dq) + 2 * sum(uq); Fb = 378 - Bd / 4; ok = pd and ceil(Fb) >= r["need"]
    print(f"#{k:2d} n={r['n']} {r['method']:3s} need {r['need']}  exact bound {float(Fb):.4f} -> ceil {ceil(Fb)}  PD={pd}  {'OK' if ok else 'FAIL'}", flush=True)
    certs.append(dict(rep=r["rep"], n=r["n"], method=r["method"], need=r["need"], fub=r["fub"], xub=r["xub"], d=[str(x) for x in dq],
                      cuts=[list(t) for t, x in zip(cuts, uq) if x > 0], u=[str(x) for x in uq if x > 0], ok=ok))
json.dump(certs, open("certificates.json", "w"))
print("ALL OK" if all(c["ok"] for c in certs) else "SOME FAILED", sum(c["ok"] for c in certs), "/", len(certs))
