"""Checker of the census proof of deg Q-(7,2) >= 315, part 1: the reduction and the input of check_census.c.

Usage: python check_setup.py ../certificate.json setup.txt

Checks, all from Pauli matrices (geometry.py):
  (L1) each line of the quadric lies in 40 of its 136 sections, and 40*314 < 136*93;
  (L2) conjugation by (I + i P(r))/sqrt2, r off the quadric, maps the quadric to itself, lines to lines, and the
       violated lines of an assignment x onto those of y(gv) = x(v) + tau(v); these maps are transitive on sections;
  (L3) the 63 of them with r commuting with p0 = XIII, r != p0, fix p0, so they preserve the section S0 and its
       outside points, and they are transitive on the points of S0;
  (L4) each line of S0 lies in 15 of its 63 hyperplanes, and 15*92 < 63*22;
  gauge: the line cocycles of S0 (functions with g(a) + g(b) + g(c) = 0 on every line) form a space of dimension 7,
       and each is the restriction of a line cocycle of the whole quadric;
  the witness of certificate.json violates exactly 315 lines.
Then writes, for the hyperplane of u0 = IIIZ and an ordering chosen here: the lines of S0, a basis of the cocycles,
the 63 generators as signed permutations, and the 42 carriers of certificate.json in this ordering."""
import sys
import json
from collections import Counter
from geometry import *

cert = json.load(open(sys.argv[1]))

# ---- (L1) sections
SEC = {p: section(p) for p in OFF}
assert all(len(s) == 315 for s in SEC.values())
cover = Counter(L for s in SEC.values() for L in s)
assert len(cover) == 1071 and set(cover.values()) == {40}
assert 40 * 314 < 136 * 93
print("L1: 136 sections of 315 lines, each line in 40; 40*314 = %d < 136*93 = %d" % (40 * 314, 136 * 93))


# ---- (L2) the Clifford unitaries (I + i P(r)) / sqrt2
def conjugation(r):
    """U P(v) U^dagger = (-1)^tau(v) P(g v) for all 255 points v; returns (g, tau) as dicts."""
    g, tau = {}, {}
    A, B = ID + 1j * MAT[r], ID - 1j * MAT[r]
    for v in NAMES:
        m = A @ MAT[v] @ B
        assert np.array_equal(np.rint(m.real) + 1j * np.rint(m.imag), m)
        g[v], ph = identify(m / 2)
        tau[v] = phase_bit(ph)
    assert sorted(g.values()) == NAMES
    return g, tau


CONJ = {r: conjugation(r) for r in OFF}
for r, (g, tau) in CONJ.items():
    assert {g[v] for v in E} == ESET
    for (a, b, c), s in LINES.items():
        L2 = tuple(sorted((g[a], g[b], g[c])))
        assert LINES[L2] == s ^ tau[a] ^ tau[b] ^ tau[c]       # so y(gv) = x(v) + tau(v) violates gL iff x violates L
orbit, todo = {P0}, [P0]
while todo:
    p = todo.pop()
    for g, _ in CONJ.values():
        if g[p] not in orbit:
            orbit.add(g[p])
            todo.append(g[p])
assert orbit == set(OFF)
for g, _ in CONJ.values():
    assert {tuple(sorted(g[v] for v in L)) for L in S0} == set(SEC[g[P0]])
print("L2: 136 unitaries (I + iP(r))/sqrt2 are sign-consistent automorphisms of the quadric, transitive on sections")

# ---- (L3) the stabiliser of p0
GENS = [r for r in OFF if COMM[r][P0] and r != P0]
assert len(GENS) == 63
for r in GENS:
    g, tau = CONJ[r]
    assert g[P0] == P0 and {g[v] for v in S0PTS} == set(S0PTS) and {g[v] for v in OUTPTS} == set(OUTPTS)
U0 = "IIIZ"
assert U0 in S0PTS
orbit, todo = {U0}, [U0]
while todo:
    u = todo.pop()
    for r in GENS:
        w = CONJ[r][0][u]
        if w not in orbit:
            orbit.add(w)
            todo.append(w)
assert orbit == set(S0PTS)
print("L3: 63 of them fix p0 = %s, preserve S0 and its 56 outside points, and are transitive on the 63 points of S0" % P0)

# ---- (L4) hyperplanes of S0
HYP = {u: [L for L in S0 if all(COMM[v][u] for v in L)] for u in S0PTS}
assert all(len(h) == 75 for h in HYP.values())
cover = Counter(L for h in HYP.values() for L in h)
assert len(cover) == 315 and set(cover.values()) == {15}
assert 15 * 92 < 63 * 22
print("L4: 63 hyperplanes of 75 lines, each line of S0 in 15; 15*92 = %d < 63*22 = %d" % (15 * 92, 63 * 22))


# ---- gauge: line cocycles, by elimination over F_2
def nullspace(points, lines):
    """Basis of {g : points -> F_2 with g(a)+g(b)+g(c) = 0 on every line}, as dicts."""
    col = {v: i for i, v in enumerate(points)}
    pivots = {}                                   # pivot column -> row (int bitmask), fully reduced
    for L in lines:
        row = 0
        for v in L:
            row ^= 1 << col[v]
        for pc, pr in pivots.items():
            if row >> pc & 1:
                row ^= pr
        if row:
            pc = row.bit_length() - 1
            for q in list(pivots):
                if pivots[q] >> pc & 1:
                    pivots[q] ^= row
            pivots[pc] = row
    free = [i for i in range(len(points)) if i not in pivots]
    basis = []
    for f in free:
        g = {v: 0 for v in points}
        g[points[f]] = 1
        for pc, pr in pivots.items():
            if pr >> f & 1:
                g[points[pc]] = 1
        assert all(g[a] ^ g[b] ^ g[c] == 0 for a, b, c in lines)
        basis.append(g)
    return basis


def rank(vectors):
    piv = {}
    for x in vectors:
        while x:
            h = x.bit_length() - 1
            if h not in piv:
                piv[h] = x
                break
            x ^= piv[h]
    return len(piv)


GS = nullspace(S0PTS, list(S0))
GE = nullspace(E, list(LINES))
assert len(GS) == 7 and len(GE) == 8
restr = [sum(g[v] << i for i, v in enumerate(S0PTS)) for g in GE]
assert rank(restr) == 7           # every cocycle of S0 extends to the quadric: completions correspond, F is invariant
print("gauge: 2^7 line cocycles of S0, each the restriction of one of the 2^8 line cocycles of the quadric")

# ---- the witness
w = {v: 0 for v in E}
for v in cert["witness_minus"]:
    assert v in ESET
    w[v] = 1
assert violated(w, LINES) == 315
print("witness: an assignment violating exactly 315 lines")

# ---- ordering for check_census.c: positions 0..5 a frame of H, 6..30 the rest of H, 31 = r0, 32..62 the rest
H = [v for v in S0PTS if COMM[v][U0]]
assert len(H) == 31 and len(HYP[U0]) == 75
assert all(sum(v in H for v in L) in (1, 3) for L in S0)
ev = lambda v: sum(g[v] << i for i, g in enumerate(GS))      # the values of the 7 basis cocycles at v
frame = []
for v in H:
    if rank([ev(x) for x in frame + [v]]) > len(frame):
        frame.append(v)
assert len(frame) == 6 and rank([ev(v) for v in H]) == 6       # 2^6 restrictions to H, separated by the frame
r0 = next(v for v in S0PTS if v not in H and rank([ev(x) for x in frame + [v]]) == 7)
ORDER = frame + [v for v in H if v not in frame] + [r0] + [v for v in S0PTS if v not in H and v != r0]
assert sorted(ORDER) == S0PTS
pos = {v: i for i, v in enumerate(ORDER)}

assert cert["section_point"] == P0
assert sorted(cert["section_points"]) == S0PTS and sorted(cert["outside_points"]) == OUTPTS
out = [str(len(S0))]
for (a, b, c), s in sorted(S0.items()):
    out.append("%d %d %d %d" % (*sorted((pos[a], pos[b], pos[c])), s))
out.append(str(len(GS)))
for g in GS:
    out.append("".join(str(g[v]) for v in ORDER))
out.append(str(len(GENS)))
for r in GENS:
    g, tau = CONJ[r]
    out.append("%d %s %s" % (COMM[r][U0], " ".join(str(pos[g[v]]) for v in ORDER), "".join(str(tau[v]) for v in ORDER)))
out.append(str(len(cert["reps"])))
for rep in cert["reps"]:
    sigma = dict(zip(cert["section_points"], map(int, rep["carrier"])))
    n = violated(sigma, S0)
    assert n == rep["n"] <= 92
    out.append("%s %d %d" % ("".join(str(sigma[v]) for v in ORDER), n, rep["orbit_size"]))
open(sys.argv[2], "w").write("\n".join(out) + "\n")
print("setup written: u0 = %s, r0 = %s, %d generators (%d commute with u0), %d carriers"
      % (U0, r0, len(GENS), sum(COMM[r][U0] for r in GENS), len(cert["reps"])))
