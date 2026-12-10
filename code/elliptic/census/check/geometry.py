"""The signed four-qubit elliptic quadric, rebuilt from the 2x2 Pauli matrices.

Part of the checker of the census proof of deg Q-(7,2) >= 315.  The checker shares no code with the search in the
parent folder: points are named by Pauli strings (qubit 0 first), and commutation, transposition, products and signs
are all read off 16x16 matrix products, never from a formula on bit vectors.  Every assert is a check."""
import itertools
import numpy as np

SIGMA = {
    "I": np.array([[1, 0], [0, 1]], dtype=complex),
    "X": np.array([[0, 1], [1, 0]], dtype=complex),
    "Y": np.array([[0, -1j], [1j, 0]], dtype=complex),
    "Z": np.array([[1, 0], [0, -1]], dtype=complex),
}
NAMES = ["".join(t) for t in itertools.product("IXYZ", repeat=4)][1:]
assert len(NAMES) == 255 and "IIII" not in NAMES
ID = np.eye(16, dtype=complex)


def _matrix(name):
    m = np.ones((1, 1), dtype=complex)
    for ch in name:
        m = np.kron(m, SIGMA[ch])
    return m


MAT = {a: _matrix(a) for a in NAMES}


def _key(m):
    """For m = c * P with c a fourth root of unity: the bytes of m divided by its first nonzero entry of row 0, and
    that entry.  All entries are in {0, 1, -1, i, -i}, so the arithmetic is exact."""
    j = int(np.flatnonzero(m[0])[0])
    c = m[0, j]
    q = m / c
    return np.concatenate([np.rint(q.real), np.rint(q.imag)]).astype(np.int8).tobytes(), c


_KEYS = {}
for _a in NAMES:
    _k, _c = _key(MAT[_a])
    assert _k not in _KEYS
    _KEYS[_k] = (_a, _c)


def identify(m):
    """m = phase * P(name): returns (name, phase)."""
    k, c = _key(m)
    a, ca = _KEYS[k]
    ph = c / ca
    assert np.array_equal(m, ph * MAT[a])
    return a, ph


def phase_bit(ph):
    assert ph in (1, -1), ph
    return 0 if ph == 1 else 1


# commutation, transposition, products
COMM = {a: {} for a in NAMES}
PROD = {}
for a in NAMES:
    for b in NAMES:
        ab, ba = MAT[a] @ MAT[b], MAT[b] @ MAT[a]
        COMM[a][b] = bool(np.array_equal(ab, ba))
        assert COMM[a][b] or np.array_equal(ab, -ba)
        if a != b:
            PROD[a, b] = identify(ab)
SYM = {}
for a in NAMES:
    if np.array_equal(MAT[a].T, MAT[a]):
        SYM[a] = True
    else:
        assert np.array_equal(MAT[a].T, -MAT[a])
        SYM[a] = False

# the quadric Q(P) = [P antisymmetric] + [P anticommutes with YIII]
CENTRE = "YIII"
QF = {a: int(not SYM[a]) ^ int(not COMM[a][CENTRE]) for a in NAMES}
for a in NAMES:        # Q is a quadratic form whose polar form is the commutator
    for b in NAMES:
        if a != b:
            assert QF[PROD[a, b][0]] == QF[a] ^ QF[b] ^ int(not COMM[a][b])
E = [a for a in NAMES if QF[a] == 0]
OFF = [a for a in NAMES if QF[a] == 1]
ESET = set(E)
assert len(E) == 119 and len(OFF) == 136          # 119 singular points: the form is elliptic (hyperbolic: 135)

# lines of the quadric and their signs: P(a) P(b) P(c) = (-1)^s I
LINES = {}
for a in E:
    for b in E:
        if a < b and COMM[a][b]:
            c, ph = PROD[a, b]
            if c in ESET:
                L = tuple(sorted((a, b, c)))
                m = MAT[L[0]] @ MAT[L[1]] @ MAT[L[2]]
                s = 0 if np.array_equal(m, ID) else 1
                assert s == 0 or np.array_equal(m, -ID)
                assert LINES.setdefault(L, s) == s
assert len(LINES) == 1071 and sum(LINES.values()) == 384


def violated(assign, lines):
    """Number of lines {a,b,c} with assign[a] + assign[b] + assign[c] != sign (values in F_2; 1 is the outcome -1)."""
    return sum((assign[a] ^ assign[b] ^ assign[c]) != s for (a, b, c), s in lines.items())


def section(p):
    return {L: s for L, s in LINES.items() if all(COMM[v][p] for v in L)}


# the section S0 of p0 = XIII, its outside points, and the outside lines
P0 = "XIII"
assert QF[P0] == 1
S0 = section(P0)
S0PTS = sorted({v for L in S0 for v in L})
OUTPTS = sorted(ESET - set(S0PTS))
OUTLINES = {L: s for L, s in LINES.items() if L not in S0}
assert len(S0) == 315 and len(S0PTS) == 63 and len(OUTPTS) == 56 and len(OUTLINES) == 756
assert all(sum(v in S0PTS for v in L) == 1 for L in OUTLINES)   # one point in the section, two outside
