/* bc3: low-memory FREE barcode search for r = 1 (lengths up to 15).
   Same rules as bc.c / bc2.c (Hawkins et al. 2018 candidates, disjoint FreeDiv decode spheres).
   Nothing is precomputed per candidate. Per word of ACGT^n it keeps:
     OWN[w]  barcode whose sphere holds w (-1 if none)   4 bytes
     TC[w]   number of chosen barcodes conflicting with candidate w   1 byte
     CAND    candidate bitmap   1 bit
   For r = 1 the FreeDiv sphere equals the closed one-operation ball (checked by -selftest), and the
   operation set is symmetric, so the conflict neighbours of x are the candidates within two operations.
   Search: iterated local search with (1,2)-swaps driven by a dirty queue, perturbation = force in a
   neighbour, undo log for rejected moves.
   Usage: bc3 n 1 [-init FILE] [-time S] [-seed X] [-out FILE] | bc3 n 1 -selftest */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef unsigned int u32;
typedef unsigned long long u64;

static int N, R, GCMAX; static u64 NW;
static const char *B = "ACGT";
static unsigned char *CAND, *TC; static int *OWN; static long NC;
#define ISC(w) ((CAND[(w) >> 3] >> ((w) & 7)) & 1)
#define IN(w) (OWN[w] == (int)(w))
static u64 RS;
static u64 rn(void) { RS ^= RS << 13; RS ^= RS >> 7; RS ^= RS << 17; return RS; }
static double now(void) { return (double)clock() / CLOCKS_PER_SEC; }

static void dec(u32 x, int *s) { for (int i = N - 1; i >= 0; i--) { s[i] = x & 3; x >>= 2; } }
static int rcb(int b) { return 3 - b; }
static int freediv(const int *a, const int *b) {      /* exact port used in bc.c / bc2.c */
  int n = N + 1, M[20][20], i, j, dg, m;
  for (i = 0; i < n; i++) { M[0][i] = i; M[i][0] = i; }
  for (i = 1; i < n - 1; i++) for (j = 1; j < n - 1; j++) {
    dg = M[i-1][j-1] + (a[i-1] != b[j-1]); m = dg;
    if (M[i-1][j] + 1 < m) m = M[i-1][j] + 1; if (M[i][j-1] + 1 < m) m = M[i][j-1] + 1; M[i][j] = m; }
  for (i = 1; i < n - 1; i++) { dg = M[n-2][i-1] + (a[n-2] != b[i-1]); m = dg;
    if (M[n-2][i] + 1 < m) m = M[n-2][i] + 1; if (M[n-1][i-1] < m) m = M[n-1][i-1]; M[n-1][i] = m; }
  for (i = 1; i < n - 1; i++) { dg = M[i-1][n-2] + (a[i-1] != b[n-2]); m = dg;
    if (M[i-1][n-1] < m) m = M[i-1][n-1]; if (M[i][n-2] + 1 < m) m = M[i][n-2] + 1; M[i][n-1] = m; }
  dg = M[n-2][n-2] + (a[n-2] != b[n-2]); m = dg;
  if (M[n-2][n-1] < m) m = M[n-2][n-1]; if (M[n-1][n-2] < m) m = M[n-1][n-2];
  return m;
}
/* candidates by depth-first search over prefixes (the rules of is_candidate are prefix checks) */
static int S[20];
static void cdfs(int L, u32 code) {
  if (L == N) { CAND[code >> 3] |= (unsigned char)(1 << (code & 7)); NC++; return; }
  int bad[4] = {0};
  if (L >= 2) {
    int at = 0, gc = 0;
    if (S[L-2] == S[L-1]) { bad[S[L-1]] = 1; if (S[L-1] == 2) bad[1] = 1; }
    for (int i = 0; i < L; i++) { if (S[i] == 0 || S[i] == 3) at++; else gc++; }
    if (at == GCMAX) bad[0] = bad[3] = 1; else if (gc == GCMAX) bad[1] = bad[2] = 1;
    for (int i = 0; i < L - 4; i++) if (rcb(S[i+2]) == S[L-2] && rcb(S[i+1]) == S[L-1]) bad[rcb(S[i])] = 1;
  }
  for (int b = 0; b < 4; b++) if (!bad[b]) { S[L] = b; cdfs(L + 1, code * 4 + b); }
}
/* closed one-operation ball (with repeats): substitution; delete at i<n-1 + append; insert at i + truncate */
static int op1(u32 x, u32 *o) {
  int k = 0; o[k++] = x;
  for (int i = 0; i < N; i++) { int sh = 2 * (N - 1 - i); for (u32 d = 1; d < 4; d++) o[k++] = x ^ (d << sh); }
  for (int i = 0; i < N - 1; i++) {
    u64 pre = (u64)x >> (2 * (N - i)), suf = x & ((1ULL << (2 * (N - 1 - i))) - 1);
    u32 base = (u32)((pre << (2 * (N - i))) | (suf << 2)); for (u32 b = 0; b < 4; b++) o[k++] = base | b; }
  for (int i = 0; i < N; i++) {
    u64 pre = (u64)x >> (2 * (N - i)), mid = ((u64)x >> 2) & ((1ULL << (2 * (N - 1 - i))) - 1);
    u32 base = (u32)((pre << (2 * (N - i))) | mid); for (u32 b = 0; b < 4; b++) o[k++] = base | (b << (2 * (N - 1 - i))); }
  return k;
}
/* small open-addressing set, cleared by version stamp */
#define HB 17
#define HM ((1u << HB) - 1)
static u32 HK[1u << HB], HS[1u << HB], HV;
static int hhas(u32 w) { u32 h = (w * 2654435761u) >> (32 - HB); while (HS[h] == HV) { if (HK[h] == w) return 1; h = (h + 1) & HM; } return 0; }
static int hins(u32 w) { u32 h = (w * 2654435761u) >> (32 - HB); while (HS[h] == HV) { if (HK[h] == w) return 0; h = (h + 1) & HM; } HS[h] = HV; HK[h] = w; return 1; }

static u32 NBL[1 << 16]; static int NBN;
static void nbrs(u32 x) {          /* candidates (other than x) whose spheres meet x's sphere */
  u32 a[256], b[256]; int ka = op1(x, a);
  HV++; NBN = 0; hins(x);
  for (int i = 0; i < ka; i++) { int kb = op1(a[i], b); for (int j = 0; j < kb; j++) { u32 v = b[j]; if (ISC(v) && hins(v)) NBL[NBN++] = v; } }
}
static int conflict(u32 x, u32 y) {
  u32 a[256], b[256]; int ka = op1(x, a), kb = op1(y, b);
  HV++; for (int i = 0; i < ka; i++) hins(a[i]);
  for (int j = 0; j < kb; j++) if (hhas(b[j])) return 1;
  return 0;
}

/* solution list with lazy deletion */
static u32 *SOL; static long NSOL, SOLCAP; static long NS;
/* dirty queue and free stack */
static u32 *DQ; static long NDQ, DQCAP; static u32 *FS; static long NFS, FSCAP;
static void push(u32 **a, long *n, long *cap, u32 v) { if (*n == *cap) { *cap = *cap * 2 + 1024; *a = realloc(*a, sizeof(u32) * *cap); } (*a)[(*n)++] = v; }
/* undo log: word << 1 | (1 = was added) */
static u64 *LG; static long NLG, LGCAP; static int LOGON = 1;

static void add(u32 x) {
  u32 a[256]; int ka = op1(x, a);
  for (int i = 0; i < ka; i++) OWN[a[i]] = (int)x;
  nbrs(x); for (int i = 0; i < NBN; i++) TC[NBL[i]]++;
  NS++; push(&SOL, &NSOL, &SOLCAP, x); push(&DQ, &NDQ, &DQCAP, x);
  if (LOGON) { if (NLG == LGCAP) { LGCAP = LGCAP * 2 + 1024; LG = realloc(LG, sizeof(u64) * LGCAP); } LG[NLG++] = ((u64)x << 1) | 1; }
}
static void del(u32 x) {
  u32 a[256]; int ka = op1(x, a);
  for (int i = 0; i < ka; i++) OWN[a[i]] = -1;
  nbrs(x);
  for (int i = 0; i < NBN; i++) { u32 v = NBL[i]; unsigned char t = --TC[v];
    if (t == 0 && !IN(v)) push(&FS, &NFS, &FSCAP, v);
    else if (t == 1 && !IN(v)) { int kv = op1(v, a); for (int j = 0; j < kv; j++) if (OWN[a[j]] >= 0) { push(&DQ, &NDQ, &DQCAP, (u32)OWN[a[j]]); break; } } }
  NS--;
  if (TC[x] == 0) push(&FS, &NFS, &FSCAP, x);         /* x itself is now outside the set */
  else if (TC[x] == 1) { int kx = op1(x, a); for (int j = 0; j < kx; j++) if (OWN[a[j]] >= 0) { push(&DQ, &NDQ, &DQCAP, (u32)OWN[a[j]]); break; } }
  if (LOGON) { if (NLG == LGCAP) { LGCAP = LGCAP * 2 + 1024; LG = realloc(LG, sizeof(u64) * LGCAP); } LG[NLG++] = (u64)x << 1; }
}
static void fill(void) { while (NFS) { u32 v = FS[--NFS]; if (!IN(v) && TC[v] == 0) add(v); } }
static void undo_to(long mark) {
  LOGON = 0;
  while (NLG > mark) { u64 e = LG[--NLG]; u32 x = (u32)(e >> 1); if (e & 1) del(x); else add(x); }
  LOGON = 1; NFS = 0; NDQ = 0;
}
static void shuffle(u32 *a, int n) { for (int i = n - 1; i > 0; i--) { int j = (int)(rn() % (u64)(i + 1)); u32 t = a[i]; a[i] = a[j]; a[j] = t; } }
static u32 L1[1 << 16];
static int try_swap(u32 x) {
  nbrs(x); int nl = 0;
  for (int i = 0; i < NBN; i++) { u32 v = NBL[i]; if (!IN(v) && TC[v] == 1) L1[nl++] = v; }
  if (nl < 2) return 0;
  shuffle(L1, nl);
  for (int i = 0; i < nl; i++) for (int j = i + 1; j < nl; j++) if (!conflict(L1[i], L1[j])) {
    u32 p = L1[i], q = L1[j]; del(x); add(p); add(q); fill(); return 1; }
  return 0;
}
static long local_search(void) { long imp = 0; while (NDQ) { u32 x = DQ[--NDQ]; if (IN(x) && try_swap(x)) imp++; } return imp; }
static int cmpu(const void *a, const void *b) { u32 x = *(const u32 *)a, y = *(const u32 *)b; return x < y ? -1 : x > y; }
static void compact(void) {
  long k = 0; for (long i = 0; i < NSOL; i++) if (IN(SOL[i])) SOL[k++] = SOL[i];
  qsort(SOL, k, sizeof(u32), cmpu); long m = 0; for (long i = 0; i < k; i++) if (!m || SOL[m-1] != SOL[i]) SOL[m++] = SOL[i];
  NSOL = m;
}
static u32 rand_member(void) { for (;;) { if (NSOL > 3 * NS + 1000) compact(); u32 x = SOL[rn() % (u64)NSOL]; if (IN(x)) return x; } }
static void save(const char *out) {
  compact(); FILE *f = fopen(out, "w"); int s[20];
  for (long i = 0; i < NSOL; i++) { dec(SOL[i], s); for (int j = 0; j < N; j++) fputc(B[s[j]], f); fputc('\n', f); }
  fclose(f);
}

static int selftest(void) {
  u32 a[256], b[256]; int s[20], t[20]; long bad = 0, tested = 0;
  int brute = N <= 7;
  u64 lim = brute ? NW : 20000;
  for (u64 q = 0; q < lim; q++) {
    u32 x = brute ? (u32)q : (u32)(rn() & (NW - 1)); dec(x, s); tested++;
    int ka = op1(x, a);
    HV++; for (int i = 0; i < ka; i++) hins(a[i]);
    for (int i = 0; i < ka; i++) { dec(a[i], t); if (freediv(s, t) > 1) { bad++; if (bad < 5) fprintf(stderr, "op1 word outside sphere\n"); }
      int kb = op1(a[i], b), back = 0; for (int j = 0; j < kb; j++) if (b[j] == x) back = 1; if (!back) { bad++; if (bad < 5) fprintf(stderr, "not symmetric\n"); } }
    if (brute) for (u32 w = 0; w < NW; w++) { dec(w, t); if (freediv(s, t) <= 1) { u32 h = (w * 2654435761u) >> (32 - HB); int found = 0;
        while (HS[h] == HV) { if (HK[h] == w) { found = 1; break; } h = (h + 1) & HM; } if (!found) { bad++; if (bad < 5) fprintf(stderr, "sphere word missed by op1\n"); } } }
  }
  printf("selftest n=%d: %ld words tested (%s), %ld problems\n", N, tested, brute ? "all words, completeness checked" : "random sample", bad);
  return bad != 0;
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: bc3 n 1 [-init FILE] [-time S] [-seed X] [-out FILE] | bc3 n 1 -selftest\n"); return 1; }
  N = atoi(argv[1]); R = atoi(argv[2]);
  if (R != 1 || N < 4 || N > 15) { fprintf(stderr, "bc3 handles r = 1, n = 4..15\n"); return 1; }
  double tlim = 60; const char *init = 0, *out = "best.txt"; int st = 0; RS = (u64)time(0) * 2654435761ULL | 1;
  for (int i = 3; i < argc; i++) {
    if (!strcmp(argv[i], "-time")) tlim = atof(argv[++i]);
    else if (!strcmp(argv[i], "-init")) init = argv[++i];
    else if (!strcmp(argv[i], "-seed")) RS = strtoull(argv[++i], 0, 10) * 0x9E3779B97F4A7C15ULL | 1;
    else if (!strcmp(argv[i], "-out")) out = argv[++i];
    else if (!strcmp(argv[i], "-selftest")) st = 1;
  }
  NW = 1ULL << (2 * N);
  if (st) return selftest();
  double be = 1e9; for (int x = 0; x < N; x++) { double e = (double)x / N - 0.6; if (e < 0) e = -e; if (e < be - 1e-12) { be = e; GCMAX = x; } }
  CAND = calloc(NW / 8 + 1, 1); TC = calloc(NW, 1); OWN = malloc(sizeof(int) * NW);
  if (!CAND || !TC || !OWN) { fprintf(stderr, "out of memory\n"); return 1; }
  memset(OWN, 0xff, sizeof(int) * NW);
  cdfs(0, 0);
  fprintf(stderr, "n=%d r=1 GCmax=%d candidates=%ld\n", N, GCMAX, NC);
  LOGON = 0;
  if (init) { FILE *f = fopen(init, "r"); char w[64]; long rd = 0, rej = 0;
    while (f && fscanf(f, "%63s", w) == 1) { u32 x = 0; int ok = (int)strlen(w) == N;
      for (int i = 0; ok && i < N; i++) { const char *p = strchr(B, w[i]); if (!p) ok = 0; else x = x * 4 + (u32)(p - B); }
      if (!ok) continue; rd++;
      if (ISC(x) && !IN(x) && TC[x] == 0 && OWN[x] < 0) add(x); else rej++; }
    if (f) fclose(f); fprintf(stderr, "init: read %ld, kept %ld, rejected %ld\n", rd, NS, rej); }
  { u64 a = (rn() | 1) & (NW - 1), b = rn() & (NW - 1);      /* greedy fill in a random (affine) order */
    for (u64 i = 0; i < NW; i++) { u32 x = (u32)((a * i + b) & (NW - 1)); if (ISC(x) && !IN(x) && TC[x] == 0) add(x); } }
  NFS = 0; fprintf(stderr, "start %ld (%.0f s)\n", NS, now());
  local_search(); fill(); local_search();
  LOGON = 1; NLG = 0;
  long best = NS; save(out);
  fprintf(stderr, "after local search %ld (%.0f s)\n", NS, now());
  double t0 = now(), lastsave = t0, lastrep = t0; long it = 0;
  while (now() - t0 < tlim) {
    it++;
    long before = NS, mark = NLG;
    int k = (rn() % 8 == 0) ? 2 : 1;
    for (int q = 0; q < k; q++) {
      u32 x = rand_member(); nbrs(x); if (!NBN) continue;
      u32 v = NBL[rn() % (u64)NBN]; if (IN(v)) continue;
      u32 a[256], own[256]; int ka = op1(v, a), no = 0;
      for (int i = 0; i < ka; i++) { int o = OWN[a[i]]; if (o >= 0) { int dup = 0; for (int z = 0; z < no; z++) if (own[z] == (u32)o) dup = 1; if (!dup) own[no++] = (u32)o; } }
      for (int z = 0; z < no; z++) del(own[z]);
      add(v); fill();
    }
    local_search(); fill();
    if (NS > best) { best = NS;
      if (now() - lastsave > 20) { save(out); lastsave = now(); }
      fprintf(stderr, "  %ld barcodes (iter %ld, %.0f s)\n", best, it, now() - t0); }
    if (NS < before && (rn() % 1000) >= 20) undo_to(mark);
    if (NS >= best) NLG = 0;                     /* log only reaches back to the last best-size state */
    else if (NS < best - 3 || NLG > 20000000) undo_to(0);
    if (now() - lastrep > 60) { fprintf(stderr, "  .. %ld iters, current %ld, best %ld (%.0f s)\n", it, NS, best, now() - t0); lastrep = now(); }
  }
  if (NS < best) undo_to(0);
  save(out);
  printf("best %ld barcodes (n=%d, r=1) after %ld iterations -> %s\n", NS, N, it, out);
  return 0;
}
