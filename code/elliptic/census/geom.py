"""Four-qubit elliptic quadric E = Q_c, c = Y on qubit 0. Points: labels v=(x|z) in F2^8 (x low 4 bits, z high 4).
Line signs computed from the Pauli phase rule for Hermitian P(x,z) = i^{x.z} X^x Z^z (checked against 2x2 matrices in selftest)."""
import itertools
n = 4; N = 1 << (2 * n); M = (1 << n) - 1
pc = lambda a: bin(a).count("1")
X = lambda v: v & M
Z = lambda v: v >> n
def B(u, v): return (pc(X(u) & Z(v)) + pc(Z(u) & X(v))) & 1
def q0(v): return pc(X(v) & Z(v)) & 1
def mulphase(vs):
    """exponent p (mod 4) with prod P_v = i^p X^x Z^z, plus (x,z)."""
    p = x = z = 0
    for v in vs:
        p += pc(X(v) & Z(v)) + 2 * pc(z & X(v)); x ^= X(v); z ^= Z(v)
    return p % 4, x, z
def line_sign(L):  # 0 => +I, 1 => -I
    p, x, z = mulphase(L); assert x == 0 and z == 0 and p % 2 == 0; return p // 2
C = 1 | (1 << n)               # Y on qubit 0
qE = lambda v: q0(v) ^ B(C, v)  # E = {v != 0 : qE(v) = 0}
E = [v for v in range(1, N) if qE(v) == 0]
Eset = set(E); idx = {v: i for i, v in enumerate(E)}
lines = sorted({tuple(sorted((u, w, u ^ w))) for u in E for w in E if u < w and not B(u, w) and (u ^ w) in Eset})
sgn = [line_sign(L) for L in lines]
off = [v for v in range(1, N) if qE(v) == 1]

def transvection(r):
    """Clifford U=(I+iP_r)/sqrt2. For P_v anticommuting with P_r: U P_v U^dag = i P_r P_v = (+/-) P_{v^r}.
    Returns perm (dict v->v') and twist tau (dict v->0/1) on E with U P_v U^dag = (-1)^tau P_perm."""
    perm, tau = {}, {}
    for v in E:
        if not B(v, r): perm[v] = v; tau[v] = 0; continue
        p, x, z = mulphase((r, v)); p = (p + 1) % 4   # i * P_r P_v = i^{p+1} X^x Z^z
        w = x | (z << n); base = pc(x & z) % 4         # P_w = i^{x.z} X^x Z^z
        d = (p - base) % 4; assert d in (0, 2)
        perm[v] = w; tau[v] = d // 2
    return perm, tau

def selftest():
    import numpy as np
    P = {(0,0): np.eye(2), (1,0): np.array([[0,1],[1,0]]), (0,1): np.array([[1,0],[0,-1]]), (1,1): np.array([[0,-1j],[1j,0]])}
    def mat(v):
        m = np.eye(1)
        for q in range(n): m = np.kron(m, P[((X(v) >> q) & 1, (Z(v) >> q) & 1)])
        return m
    import random; random.seed(1)
    for L, s in random.sample(list(zip(lines, sgn)), 200):
        prod = mat(L[0]) @ mat(L[1]) @ mat(L[2]); assert np.allclose(prod, (-1) ** s * np.eye(N // 1 if False else 16))
    for r in random.sample(off, 5):
        U = (np.eye(16) + 1j * mat(r)) / np.sqrt(2); perm, tau = transvection(r)
        for v in random.sample(E, 30): assert np.allclose(U @ mat(v) @ U.conj().T, (-1) ** tau[v] * mat(perm[v]))
    return True
