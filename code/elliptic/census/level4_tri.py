import pickle, numpy as np, cvxpy as cp, itertools, warnings; warnings.filterwarnings("ignore")
import logging; logging.disable(logging.WARNING)
res = pickle.load(open("level4.pkl", "rb"))
T = np.array(list(itertools.combinations(range(56), 3)))
SG = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]   # s1*Yab + s2*Ybc + s3*Yac >= -1 for x in {+-1}
for k, r in enumerate(res):
    if r["method"] != "needs cuts": continue
    M = r["M"]; Y = cp.Variable((56, 56), symmetric=True); cuts = []
    for it in range(30):
        cons = [cp.diag(Y) == 1, Y >> 0] + [s1 * Y[a, b] + s2 * Y[b, c] + s3 * Y[a, c] >= -1 for (a, b, c, s1, s2, s3) in cuts]
        prob = cp.Problem(cp.Maximize(cp.trace(M @ Y) / 4), cons); prob.solve(solver="CLARABEL")
        b = 378 - prob.value; Yv = Y.value
        viol = []
        for s1, s2, s3 in SG:
            v = s1 * Yv[T[:, 0], T[:, 1]] + s2 * Yv[T[:, 1], T[:, 2]] + s3 * Yv[T[:, 0], T[:, 2]] + 1
            for i in np.where(v < -1e-4)[0]: viol.append((v[i], *T[i], s1, s2, s3))
        print(f"#{k} n={r['n']} need {r['need']}  iter {it}: bound {b:.3f}, cuts {len(cuts)}, violated {len(viol)}", flush=True)
        if np.ceil(b - 1e-6) >= r["need"] or not viol: break
        viol.sort(); cuts += [tuple(map(int, t[1:4])) + tuple(t[4:]) for t in viol[:300]]
    r["tri"] = b; r["cuts"] = cuts; r["method"] = "tri" if np.ceil(b - 1e-6) >= r["need"] else "FAILED"
pickle.dump(res, open("level4.pkl", "wb"))
print({m: sum(r["method"] == m for r in res) for m in ("eig", "sdp", "tri", "FAILED")})
