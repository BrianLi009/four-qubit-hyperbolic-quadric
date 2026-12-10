"""Orbits of the 18,752 H-classes under the transvections fixing p0 and u0 (with sign twists), modulo Γ|H."""
lines = open("s0b.txt").read().split("\n"); k = 0
nl = int(lines[k]); k += 1; L = [tuple(map(int, lines[k + i].split())) for i in range(nl)]; k += nl
ng = int(lines[k]); k += 1; G = [list(map(int, lines[k + i].split())) for i in range(ng)]; k += ng
ngen = int(lines[k]); k += 1; gens = []
for i in range(ngen):
    a = list(map(int, lines[k + i].split())); fix, pm, tw = a[0], a[1:64], a[64:127]
    if fix: gens.append((pm, tw))
Hmask = (1 << 31) - 1
gH = {}
for g in G:
    m = sum(b << j for j, b in enumerate(g[:31])); gH[m & 0x3F] = m   # key: values on H-frame (positions 0..5)
assert len(gH) == 64
canon = lambda y: y ^ gH[y & 0x3F]
def act(pm, tw, y):
    z = 0
    for j in range(31):
        if ((y >> j) ^ tw[j]) & 1: z |= 1 << pm[j]
    assert z >> 31 == 0
    return canon(z)
Hl = [l for l in L if l[2] < 31]
nH = lambda y: sum(((y >> a) ^ (y >> b) ^ (y >> c) ^ s) & 1 for a, b, c, s in Hl)
C1 = [int(x) for x in open("level1.out")]; S = set(C1); assert all(canon(y) == y for y in C1)
seen, reps = set(), []
for y in C1:
    if y in seen: continue
    orb, fr = {y}, [y]
    while fr:
        u = fr.pop()
        for pm, tw in gens:
            w = act(pm, tw, u)
            assert w in S          # nH is invariant, so the orbit stays inside the level-1 list
            if w not in orb: orb.add(w); fr.append(w)
    seen |= orb; reps.append((y, nH(y), len(orb)))
print(len(reps), "orbits; (nH, size):", sorted((n, s) for _, n, s in reps))
open("level1_reps.txt", "w").write("".join(f"{y} {n} {s}\n" for y, n, s in reps))
