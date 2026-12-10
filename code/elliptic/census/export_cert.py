"""Write certificate.json: the 42 carriers and their completion certificates, with every point named by its Pauli string
(qubit 0 first), so that the checker in check/ needs no file of the search except this one.
Also writes a witness with 315 violated lines: the rule eps*(P) = (-1)^([P has X-part and Z-part] + floor(#Y / 2))."""
import json
from geom import *

name = lambda v: "".join("IXZY"[((X(v) >> q) & 1) | (((Z(v) >> q) & 1) << 1)] for q in range(n))
P = json.load(open("s0b_points.json"))["P"]
Sset = set(P)
O = [v for v in E if v not in Sset]
size = {int(l.split()[0]): int(l.split()[2]) for l in open("level3_reps.txt")}
certs = json.load(open("certificates.json"))
assert len(certs) == 42 and all(c["ok"] for c in certs)

eps = lambda v: ((1 if X(v) and Z(v) else 0) + pc(X(v) & Z(v)) // 2) % 2
viol = sum((eps(a) ^ eps(b) ^ eps(c)) != s for (a, b, c), s in zip(lines, sgn))
assert viol == 315, viol

out = {
    "quadric": "Q_c, c = YIII: the observables P with [P symmetric] = [P commutes with YIII]",
    "section_point": name(json.load(open("instance.json"))["p0"]),
    "section_points": [name(v) for v in P],
    "outside_points": [name(v) for v in O],
    "witness_minus": [name(v) for v in E if eps(v)],
    "reps": [],
}
for c in sorted(certs, key=lambda c: (c["n"], c["rep"])):
    out["reps"].append({
        "carrier": "".join(str((c["rep"] >> j) & 1) for j in range(63)),
        "n": c["n"], "orbit_size": size[c["rep"]], "method": c["method"],
        "completion": "".join("0" if t == 1 else "1" for t in c["xub"]), "completion_violated": c["fub"],
        "d": c["d"], "cuts": c["cuts"], "u": c["u"],
    })
json.dump(out, open("certificate.json", "w"), indent=0)
print("wrote certificate.json:", len(out["reps"]), "carriers,", sum(r["orbit_size"] for r in out["reps"]), "classes;",
      {m: sum(r["method"] == m for r in out["reps"]) for m in ("eig", "sdp", "tri")})
