import pickle, numpy as np, cvxpy as cp, warnings; warnings.filterwarnings("ignore")
res = pickle.load(open("level4.pkl", "rb"))
for k, r in enumerate(res):
    if np.ceil(r["eig"] - 1e-9) >= r["need"]: r["method"] = "eig"; continue
    M = r["M"]; Y = cp.Variable((56, 56), symmetric=True)
    prob = cp.Problem(cp.Maximize(cp.trace(M @ Y) / 4), [cp.diag(Y) == 1, Y >> 0]); prob.solve(solver="CLARABEL")
    b = 378 - prob.value; r["sdp"] = b; r["method"] = "sdp" if np.ceil(b - 1e-6) >= r["need"] else "needs cuts"
    print(f"#{k} n={r['n']} need {r['need']}  eig {r['eig']:.3f}  SDP {b:.3f}  -> {r['method']}", flush=True)
pickle.dump(res, open("level4.pkl", "wb"))
