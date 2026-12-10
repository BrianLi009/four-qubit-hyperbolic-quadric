// Checker of the census proof of deg Q-(7,2) >= 315, part 2: the census.  Shares no code with the search.
// Input: setup.txt, written by check_setup.py from Pauli matrices.  Points of the section S0 are positions 0..62:
// 0..30 the hyperplane H (0..5 a frame of H), 31 the point r0, 32..62 the other points.  An assignment is a 63-bit
// word; the group acts by y'(perm[j]) = y(j) + twist(j), and the gauge group is the 2^7 line cocycles.
//
// Claim checked: every assignment of S0 with at most 92 violated lines lies, up to the group and the gauge, in the
// orbit of one of the listed carriers.  Argument (the reduction is checked by check_setup.py):
//   some hyperplane has at most 21 violated lines; the group is transitive on hyperplanes, so we may take H; after a
//   gauge the assignment vanishes on the frame and at r0; its restriction to H is then one of the classes of level 1,
//   and a group element fixing H moves it to an orbit representative; so the assignment is one of the completions of
//   level 2, and `final` checks that each of these lies in the closure of the listed carriers.
//
//   check_census setup.txt level1 reps.txt          all 2^25 classes on H, those with nH <= 21, their orbits
//   check_census setup.txt level2 reps.txt k K out  for the representatives with index = k mod K: all 2^31 completions
//   check_census setup.txt final  reps.txt out...   closure of the carriers; coverage; recount
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef uint64_t u64;
#define DIE(...) do { fprintf(stderr, "FAIL: " __VA_ARGS__); fprintf(stderr, "\n"); exit(1); } while (0)
#define HMASK ((1ULL << 31) - 1)
#define NMAX 92
#define HMAX 21

static int NL, LA[400], LB[400], LC[400], LS[400];
static u64 LM[400];
static int NHL, HL[400], NOL, OL[400];
static u64 GAUGE[128], CAN[128], CANH[64];
static int NG, GFIX[64], GP[64][63];
static u64 GT[64], TAB[64][8][256];
static int NR, REPN[64];
static u64 REP[64], REPSIZE[64];

static inline int par(u64 x) { return __builtin_parityll(x); }
static int nviol(u64 y) { int n = 0; for (int i = 0; i < NL; i++) n += par(y & LM[i]) ^ LS[i]; return n; }
static int nviolH(u64 y) { int n = 0; for (int k = 0; k < NHL; k++) n += par(y & LM[HL[k]]) ^ LS[HL[k]]; return n; }
static inline int key(u64 y) { return (int)(y & 63) | (int)((y >> 31 & 1) << 6); }
static inline u64 canon(u64 y) { return y ^ CAN[key(y)]; }
static inline u64 canonH(u64 y) { return y ^ CANH[y & 63]; }
static inline u64 act(int g, u64 y) {
    u64 v = y ^ GT[g], z = 0;
    for (int c = 0; c < 8; c++) z |= TAB[g][c][(v >> (8 * c)) & 255];
    return z;
}
static u64 readbits(FILE *f) {
    char s[128]; if (fscanf(f, "%100s", s) != 1 || strlen(s) != 63) DIE("bad bit string");
    u64 m = 0; for (int j = 0; j < 63; j++) { if (s[j] != '0' && s[j] != '1') DIE("bad bit"); if (s[j] == '1') m |= 1ULL << j; }
    return m;
}

static void setup(const char *fn) {
    FILE *f = fopen(fn, "r"); if (!f) DIE("cannot open %s", fn);
    if (fscanf(f, "%d", &NL) != 1 || NL != 315) DIE("lines");
    static int lineof[63][63];
    memset(lineof, -1, sizeof lineof);
    for (int i = 0; i < NL; i++) {
        if (fscanf(f, "%d %d %d %d", &LA[i], &LB[i], &LC[i], &LS[i]) != 4) DIE("line %d", i);
        if (!(0 <= LA[i] && LA[i] < LB[i] && LB[i] < LC[i] && LC[i] < 63) || (LS[i] | 1) != 1) DIE("line %d", i);
        LM[i] = 1ULL << LA[i] | 1ULL << LB[i] | 1ULL << LC[i];
        if (lineof[LA[i]][LB[i]] >= 0) DIE("two lines through two points");
        lineof[LA[i]][LB[i]] = lineof[LA[i]][LC[i]] = lineof[LB[i]][LC[i]] = i;
        if (LC[i] < 31) HL[NHL++] = i; else OL[NOL++] = i;
    }
    if (NHL != 75 || NOL != 240) DIE("hyperplane");
    for (int k = 0; k < NOL; k++) if (LB[OL[k]] < 31) DIE("a line with two points in H is not in H");
    // gauge: 2^7 cocycles, separated by their values on the frame and r0; 2^6 restrictions to H
    int nb; u64 basis[8];
    if (fscanf(f, "%d", &nb) != 1 || nb != 7) DIE("gauge");
    for (int b = 0; b < 7; b++) {
        basis[b] = readbits(f);
        for (int i = 0; i < NL; i++) if (par(basis[b] & LM[i])) DIE("not a cocycle");
    }
    for (int k = 0; k < 128; k++) CAN[k] = ~0ULL;
    for (int k = 0; k < 64; k++) CANH[k] = ~0ULL;
    for (int m = 0; m < 128; m++) {
        u64 g = 0; for (int b = 0; b < 7; b++) if (m >> b & 1) g ^= basis[b];
        GAUGE[m] = g;
        if (CAN[key(g)] != ~0ULL) DIE("the frame does not separate the cocycles");
        CAN[key(g)] = g;
        if (CANH[g & 63] == ~0ULL) CANH[g & 63] = g & HMASK;
        else if (CANH[g & 63] != (g & HMASK)) DIE("the frame of H does not separate the restrictions to H");
    }
    // generators: signed permutations mapping lines to lines with the right signs
    if (fscanf(f, "%d", &NG) != 1 || NG < 1 || NG > 64) DIE("generators");
    for (int g = 0; g < NG; g++) {
        if (fscanf(f, "%d", &GFIX[g]) != 1) DIE("generator");
        u64 seen = 0;
        for (int j = 0; j < 63; j++) { if (fscanf(f, "%d", &GP[g][j]) != 1 || GP[g][j] < 0 || GP[g][j] > 62) DIE("perm"); seen |= 1ULL << GP[g][j]; }
        if (seen != (1ULL << 63) - 1) DIE("not a permutation");
        GT[g] = readbits(f);
        for (int i = 0; i < NL; i++) {
            int p[3] = { GP[g][LA[i]], GP[g][LB[i]], GP[g][LC[i]] }, t;
            if (p[0] > p[1]) { t = p[0]; p[0] = p[1]; p[1] = t; }
            if (p[1] > p[2]) { t = p[1]; p[1] = p[2]; p[2] = t; }
            if (p[0] > p[1]) { t = p[0]; p[0] = p[1]; p[1] = t; }
            int j = lineof[p[0]][p[1]];
            if (j < 0 || LC[j] != p[2]) DIE("generator %d does not map lines to lines", g);
            if (LS[j] != (LS[i] ^ par(GT[g] & LM[i]))) DIE("generator %d is not sign-consistent", g);
        }
        if (GFIX[g]) for (int j = 0; j < 63; j++) if ((j < 31) != (GP[g][j] < 31)) DIE("generator %d does not fix H", g);
        for (int c = 0; c < 8; c++) for (int b = 0; b < 256; b++) {
            u64 z = 0;
            for (int t = 0; t < 8; t++) { int j = 8 * c + t; if (j < 63 && (b >> t & 1)) z |= 1ULL << GP[g][j]; }
            TAB[g][c][b] = z;
        }
    }
    if (fscanf(f, "%d", &NR) != 1 || NR < 1 || NR > 64) DIE("carriers");
    for (int r = 0; r < NR; r++) {
        REP[r] = readbits(f);
        if (fscanf(f, "%d %llu", &REPN[r], (unsigned long long *)&REPSIZE[r]) != 2) DIE("carrier");
        if (nviol(REP[r]) != REPN[r] || REPN[r] > NMAX) DIE("carrier %d: wrong number of violated lines", r);
    }
    fclose(f);
}

// ---- level 1
static u64 *L1; static long NL1;
static long find1(u64 y) { long lo = 0, hi = NL1 - 1; while (lo <= hi) { long m = (lo + hi) / 2; if (L1[m] == y) return m; if (L1[m] < y) lo = m + 1; else hi = m - 1; } return -1; }
static int NREP1; static u64 REP1[4096]; static int REP1N[4096]; static long REP1SIZE[4096];

static void level1(void) {
    L1 = malloc(sizeof(u64) << 20); NL1 = 0;
    for (u64 m = 0; m < (1ULL << 25); m++) {
        u64 y = m << 6;
        if (nviolH(y) <= HMAX) { if (NL1 >> 20) DIE("too many classes"); L1[NL1++] = y; }
    }
    char *seen = calloc(NL1, 1); long *stack = malloc(sizeof(long) * NL1);
    for (long i = 0; i < NL1; i++) {
        if (seen[i]) continue;
        long top = 0, size = 0; int n0 = nviolH(L1[i]);
        seen[i] = 1; stack[top++] = i;
        while (top) {
            u64 y = L1[stack[--top]]; size++;
            for (int g = 0; g < NG; g++) {
                if (!GFIX[g]) continue;
                u64 z = canonH(act(g, y) & HMASK);
                long j = find1(z);
                if (j < 0 || nviolH(z) != n0) DIE("level 1 is not closed under the group");
                if (!seen[j]) { seen[j] = 1; stack[top++] = j; }
            }
        }
        if (NREP1 >= 4096) DIE("too many orbits");
        REP1[NREP1] = L1[i]; REP1N[NREP1] = n0; REP1SIZE[NREP1] = size; NREP1++;
    }
    free(seen); free(stack);
}

static void readreps(const char *fn) {       // the orbit representatives of level 1, recomputed here and compared
    level1();
    FILE *f = fopen(fn, "r"); if (!f) DIE("cannot open %s", fn);
    for (int i = 0; i < NREP1; i++) {
        unsigned long long y; int n; long s;
        if (fscanf(f, "%llu %d %ld", &y, &n, &s) != 3 || y != REP1[i] || n != REP1N[i] || s != REP1SIZE[i]) DIE("%s differs", fn);
    }
    fclose(f);
}

// ---- level 2: positions 32..47 (a) and 48..62 (b); the violated outside lines are C xor VA[a] xor VB[b]
typedef struct { u64 w[4]; } bits240;
static void level2(int idx, FILE *o) {
    u64 rho = REP1[idx];
    bits240 C = { { 0, 0, 0, 0 } }, PM[63];
    memset(PM, 0, sizeof PM);
    for (int k = 0; k < NOL; k++) {
        int i = OL[k];
        if (par(rho & LM[i]) ^ LS[i]) C.w[k >> 6] |= 1ULL << (k & 63);
        if (LB[i] >= 32) PM[LB[i]].w[k >> 6] |= 1ULL << (k & 63);
        if (LC[i] >= 32) PM[LC[i]].w[k >> 6] |= 1ULL << (k & 63);
    }
    bits240 *VA = malloc(sizeof(bits240) << 16), *VB = malloc(sizeof(bits240) << 15);
    memset(&VA[0], 0, sizeof(bits240)); memset(&VB[0], 0, sizeof(bits240));
    for (u64 a = 1; a < (1ULL << 16); a++) { int t = __builtin_ctzll(a); for (int q = 0; q < 4; q++) VA[a].w[q] = VA[a & (a - 1)].w[q] ^ PM[32 + t].w[q]; }
    for (u64 b = 1; b < (1ULL << 15); b++) { int t = __builtin_ctzll(b); for (int q = 0; q < 4; q++) VB[b].w[q] = VB[b & (b - 1)].w[q] ^ PM[48 + t].w[q]; }
    u64 head = rho | 1ULL << 63, count = 0; int best = 999;
    long at = ftell(o);
    fwrite(&head, 8, 1, o); fwrite(&count, 8, 1, o);
    for (u64 b = 0; b < (1ULL << 15); b++) {
        u64 c0 = C.w[0] ^ VB[b].w[0], c1 = C.w[1] ^ VB[b].w[1], c2 = C.w[2] ^ VB[b].w[2], c3 = C.w[3] ^ VB[b].w[3];
        for (u64 a = 0; a < (1ULL << 16); a++) {
            int n = REP1N[idx] + __builtin_popcountll(c0 ^ VA[a].w[0]) + __builtin_popcountll(c1 ^ VA[a].w[1])
                  + __builtin_popcountll(c2 ^ VA[a].w[2]) + __builtin_popcountll(c3 ^ VA[a].w[3]);
            if (n < best) best = n;
            if (n <= NMAX) {
                u64 y = rho | a << 32 | b << 48;
                if (nviol(y) != n) DIE("level 2: inconsistent count");
                fwrite(&y, 8, 1, o); count++;
            }
        }
    }
    fseek(o, at + 8, SEEK_SET); fwrite(&count, 8, 1, o); fseek(o, 0, SEEK_END);
    printf("level 2, representative %d (nH = %d, orbit of %ld): %llu completions with n <= %d, minimum n = %d\n",
           idx, REP1N[idx], REP1SIZE[idx], (unsigned long long)count, NMAX, best);
    free(VA); free(VB);
}

// ---- final: closure of the carriers
#define HBITS 25
static u64 *TABLE;
static inline u64 slot(u64 x) { x ^= x >> 29; x *= 0xBF58476D1CE4E5B9ULL; x ^= x >> 32; return x >> (64 - HBITS) ^ (x & ((1ULL << HBITS) - 1)); }
static int lookup(u64 x, int insert) {      // 1 if present (before the call)
    u64 i = slot(x) & ((1ULL << HBITS) - 1);
    while (TABLE[i] != ~0ULL) { if (TABLE[i] == x) return 1; i = (i + 1) & ((1ULL << HBITS) - 1); }
    if (insert) TABLE[i] = x;
    return 0;
}

static void final(int nfiles, char **files) {
    size_t cap = 20000000, total = 0;
    TABLE = malloc(sizeof(u64) << HBITS); memset(TABLE, 0xff, sizeof(u64) << HBITS);
    u64 *Q = malloc(sizeof(u64) * cap);
    for (int r = 0; r < NR; r++) {
        u64 c = canon(REP[r]);
        if (lookup(c, 1)) DIE("carrier %d lies in the orbit of an earlier carrier", r);
        size_t head = total, tail = total; Q[tail++] = c;
        while (head < tail) {
            u64 y = Q[head++];
            if (nviol(y) != REPN[r]) DIE("n is not constant on the orbit of carrier %d", r);
            for (int g = 0; g < NG; g++) {
                u64 z = canon(act(g, y));
                if (!lookup(z, 1)) { if (tail >= cap) DIE("more than %zu classes", cap); Q[tail++] = z; }
            }
        }
        if (tail - total != REPSIZE[r]) DIE("carrier %d: orbit of %zu classes, listed %llu", r, tail - total, (unsigned long long)REPSIZE[r]);
        total = tail;
    }
    printf("closure: %d carriers have pairwise disjoint orbits with %zu classes in all, each orbit with constant n <= %d\n", NR, total, NMAX);
    // coverage: every completion of level 2 is in the closure
    char *done = calloc(NREP1, 1); u64 carriers = 0, expect = 0;
    for (int k = 0; k < nfiles; k++) {
        FILE *f = fopen(files[k], "rb"); if (!f) DIE("cannot open %s", files[k]);
        u64 head, count, y;
        while (fread(&head, 8, 1, f) == 1) {
            if (!(head >> 63) || fread(&count, 8, 1, f) != 1) DIE("%s: bad record", files[k]);
            int idx = -1; for (int i = 0; i < NREP1; i++) if (REP1[i] == (head & ~(1ULL << 63))) idx = i;
            if (idx < 0 || done[idx]) DIE("%s: unknown or repeated representative", files[k]);
            done[idx] = 1; expect += count * (u64)REP1SIZE[idx];
            for (u64 t = 0; t < count; t++) {
                if (fread(&y, 8, 1, f) != 1) DIE("%s: truncated", files[k]);
                if ((y & HMASK) != REP1[idx] || canon(y) != y || nviol(y) > NMAX) DIE("%s: bad completion", files[k]);
                if (!lookup(y, 0)) DIE("a completion with n <= %d is in no orbit of the listed carriers", NMAX);
                carriers++;
            }
        }
        fclose(f);
    }
    for (int i = 0; i < NREP1; i++) if (!done[i]) DIE("representative %d of level 1 was not completed", i);
    printf("coverage: all %llu completions of the %d representatives lie in the closure\n", (unsigned long long)carriers, NREP1);
    // recount: the classes of the closure with nH <= 21 are exactly the completions of all classes of level 1
    u64 c0 = 0;
    for (size_t i = 0; i < total; i++) if (nviolH(Q[i]) <= HMAX) c0++;
    if (c0 != expect) DIE("recount: %llu classes of the closure have nH <= %d, level 2 gives %llu", (unsigned long long)c0, HMAX, (unsigned long long)expect);
    printf("recount: %llu classes with nH <= %d and n <= %d, both in the closure and from level 2\n", (unsigned long long)c0, HMAX, NMAX);
    printf("CENSUS CHECKED: every assignment of the section with at most %d violated lines is, up to the group and the gauge, one of the %d carriers\n", NMAX, NR);
}

int main(int argc, char **argv) {
    if (argc < 4) DIE("usage");
    setup(argv[1]);
    if (!strcmp(argv[2], "level1")) {
        level1();
        FILE *o = fopen(argv[3], "w"); long sum = 0;
        for (int i = 0; i < NREP1; i++) { fprintf(o, "%llu %d %ld\n", (unsigned long long)REP1[i], REP1N[i], REP1SIZE[i]); sum += REP1SIZE[i]; }
        fclose(o);
        if (sum != NL1) DIE("orbit sizes");
        printf("level 1: %ld of the 2^25 classes on H have nH <= %d, in %d orbits of the stabiliser\n", NL1, HMAX, NREP1);
    } else if (!strcmp(argv[2], "level2") && argc == 7) {
        readreps(argv[3]);
        int k = atoi(argv[4]), K = atoi(argv[5]);
        FILE *o = fopen(argv[6], "wb+"); if (!o) DIE("cannot write %s", argv[6]);
        for (int i = 0; i < NREP1; i++) if (i % K == k) level2(i, o);
        fclose(o);
    } else if (!strcmp(argv[2], "final")) {
        readreps(argv[3]);
        final(argc - 4, argv + 4);
    } else DIE("usage");
    return 0;
}
