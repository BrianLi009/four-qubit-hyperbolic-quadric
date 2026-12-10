"""Checker of the census proof of deg Q-(7,2) >= 315, part 3: the completion bounds, in exact rational arithmetic.

Usage: python check_cert.py ../certificate.json

For a carrier sigma on the 63 points of the section S0, with n violated lines of S0, let F be the least number of
violated outside lines over all values X in {+1,-1}^56 of the outside points.  Each of the 756 outside lines has one
point w in S0 and two outside points a, b, and it is violated iff X_a X_b != (-1)^(s + sigma(w)).  Hence

    violated outside lines = 378 - X^T M X / 4,    M_ab = M_ba = sum over the lines through a, b of (-1)^(s + sigma(w)).

A certificate is a diagonal D and multipliers u_t >= 0 of triangle forms T_t(X) = 2 (s1 X_a X_b + s2 X_b X_c +
s3 X_a X_c), which are >= -2 on sign vectors.  If D - M - sum_t u_t T_t is positive definite, then for sign vectors
X^T M X <= tr D + 2 sum_t u_t =: B, so F >= 378 - B/4, and F >= ceil(378 - B/4) because F is an integer.
The matrix M is rebuilt here from Pauli matrices; positive definiteness is checked by exact elimination (all pivots
positive).

Each carrier also comes with one completion, which is evaluated on the 756 outside lines and gives F <= its number of
violated lines.  A carrier is tight if this gives n + F = 315; for every other carrier the certificate must give
n + F >= 316."""
import sys
import json
from fractions import Fraction
from math import ceil
from geometry import *

cert = json.load(open(sys.argv[1]))
assert sorted(cert["section_points"]) == S0PTS and sorted(cert["outside_points"]) == OUTPTS
SP, OP = cert["section_points"], cert["outside_points"]
idx = {v: i for i, v in enumerate(OP)}
inS = set(S0PTS)


def positive_definite(A):
    """Exact LDL^T on a symmetric matrix of Fractions: positive definite iff every pivot is positive."""
    n = len(A)
    A = [row[:] for row in A]
    assert all(A[i][j] == A[j][i] for i in range(n) for j in range(n))
    for k in range(n):
        if A[k][k] <= 0:
            return False
        for i in range(k + 1, n):
            if A[i][k] != 0:
                f = A[i][k] / A[k][k]
                for j in range(k + 1, n):
                    A[i][j] -= f * A[k][j]
    return True


worst = None
tight = []
assert len(cert["reps"]) == 42
for r, rep in enumerate(cert["reps"]):
    sigma = dict(zip(SP, map(int, rep["carrier"])))
    assert len(rep["carrier"]) == 63 and set(rep["carrier"]) <= {"0", "1"}
    n = violated(sigma, S0)
    assert n == rep["n"] <= 92
    M = [[Fraction(0)] * 56 for _ in range(56)]
    for L, s in OUTLINES.items():
        (w,) = [v for v in L if v in inS]
        a, b = (idx[v] for v in L if v not in inS)
        wt = -1 if (s ^ sigma[w]) else 1
        M[a][b] += wt
        M[b][a] += wt
    d = [Fraction(x) for x in rep["d"]]
    u = [Fraction(x) for x in rep["u"]]
    assert len(d) == 56 and len(u) == len(rep["cuts"]) and all(x >= 0 for x in u)
    A = [[(d[i] if i == j else 0) - M[i][j] for j in range(56)] for i in range(56)]
    for (a, b, c, s1, s2, s3), ut in zip(rep["cuts"], u):
        assert len({a, b, c}) == 3 and all(0 <= x < 56 for x in (a, b, c)) and {s1, s2, s3} <= {1, -1}
        assert min(s1 * xa * xb + s2 * xb * xc + s3 * xa * xc
                   for xa in (1, -1) for xb in (1, -1) for xc in (1, -1)) >= -1        # T_t >= -2 on sign vectors
        for i, j, sg in ((a, b, s1), (b, c, s2), (a, c, s3)):
            A[i][j] -= ut * sg
            A[j][i] -= ut * sg
    assert positive_definite(A), "carrier %d: not positive definite" % r
    B = sum(d) + 2 * sum(u)
    F = ceil(378 - B / 4)
    assert len(rep["completion"]) == 56 and set(rep["completion"]) <= {"0", "1"}
    full = dict(sigma)
    full.update(zip(OP, map(int, rep["completion"])))
    Fup = violated(full, OUTLINES)
    assert Fup == rep["completion_violated"] and F <= Fup
    if n + Fup == 315:
        assert n + F == 315
        tight.append((n, rep["orbit_size"]))
    else:
        assert n + F >= 316, "carrier %d: n + F >= %d only" % (r, n + F)
    worst = n + F if worst is None else min(worst, n + F)
    print("carrier %2d: n = %2d, orbit of %7d classes, %3d triangle multipliers, %d <= F <= %d (bound %.4f), n + F %s %d"
          % (r, n, rep["orbit_size"], len(u), F, Fup, float(378 - B / 4), "=" if F == Fup else ">=", n + F))
assert worst == 315
print("CERTIFICATES CHECKED: n + F >= 315 for all 42 carriers, with equality for exactly %d of them (%s) and n + F >= 316 for the others"
      % (len(tight), "; ".join("n = %d, %d classes" % t for t in sorted(tight))))
