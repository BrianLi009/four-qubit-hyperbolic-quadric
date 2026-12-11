"""Data for the prototype of the census checker: line masks of the hyperplane H (point 2) of the section S (vector 17)
of the elliptic quadric Q_17, in the conventions of the Lean development (bit i = x_i, bit i+4 = z_i).
Writes ProtoData.lean.    python gen.py"""
def xb(v, i): return (v >> i) & 1
def zb(v, i): return (v >> (i + 4)) & 1
def symp(u, v): return sum(xb(u, i) & zb(v, i) ^ zb(u, i) & xb(v, i) for i in range(4)) & 1
def Q(w, v): return (sum(xb(v, i) & zb(v, i) for i in range(4)) + symp(w, v)) & 1
P1 = {(1,0,1,1): 1, (1,0,0,1): 3, (1,1,1,0): 3, (1,1,0,1): 1, (0,1,1,0): 1, (0,1,1,1): 3}
def phase(u, v): return sum(P1.get((xb(u, i), zb(u, i), xb(v, i), zb(v, i)), 0) for i in range(4)) % 4
def negB(a, b): return int(phase(a, b) == 2)
def ctx(w): return [(a, b) for a in range(256) for b in range(256) if a < b < a ^ b
                    and all(0 < p < 256 and Q(w, p) == 0 for p in (a, b, a ^ b)) and symp(a, b) == 0]
W=17; P0=17
E=ctx(W); assert len(E)==1071
S=[t for t in E if symp(t[0],P0)==0 and symp(t[1],P0)==0]; assert len(S)==315
Spts=sorted({p for a,b in S for p in (a,b,a^b)}); assert len(Spts)==63
U0=Spts[0]
H=[t for t in S if symp(t[0],U0)==0 and symp(t[1],U0)==0]; print(len(H))
Hpts=sorted({p for a,b in H for p in (a,b,a^b)}); print(len(Hpts), U0)
# gauge: functionals v -> symp(v,c); pick points greedily whose functional-restriction vectors are independent
def rank_add(basis, v):
    for b in basis: v=min(v, v^b)
    if v: basis.append(v); return True
    return False
vec=lambda p: sum(symp(p,1<<i)<<i for i in range(8))   # the functional c -> symp(p,c) as coordinates
gH=[]; bas=[]
for p in Hpts:
    if rank_add(bas, vec(p)): gH.append(p)
gS=list(gH); 
for p in Spts:
    if p not in Hpts and rank_add(bas, vec(p)): gS.append(p)
print("gauge points in H:",len(gH),"in S:",len(gS))
freeH=[p for p in Hpts if p not in gH]; freeO=[p for p in Spts if p not in Hpts and p not in gS]
print(len(freeH), len(freeO))
def masks(pts, lines):
    idx={frozenset((a,b,a^b)):i for i,(a,b) in enumerate(lines)}
    out=[]
    for p in pts:
        m=0
        for i,(a,b) in enumerate(lines):
            if p in (a,b,a^b): m|=1<<i
        out.append(m)
    return out
sgn=lambda lines: sum(negB(a,b)<<i for i,(a,b) in enumerate(lines))
# order lines of S so that the 75 lines of H come first
Sord=H+[t for t in S if t not in H]
mH=masks(freeH,H); s1=sgn(H)
mO=masks(freeO,Sord); mHS=masks(freeH,Sord); sS=sgn(Sord)
def words(m,n): return ", ".join("0x%x"%((m>>(64*i))&(2**64-1)) for i in range(n))
L=["def mH : Array UInt64 := #[%s]"%", ".join(words(m,2) for m in mH), "def s1 : Array UInt64 := #[%s]"%words(s1,2),
   "def mO : Array UInt64 := #[%s]"%", ".join(words(m,5) for m in mO), "def mHS : Array UInt64 := #[%s]"%", ".join(words(m,5) for m in mHS),
   "def sS : Array UInt64 := #[%s]"%words(sS,5)]
open('ProtoData.lean','w').write("\n".join(L)+"\n")
