/* bc5: low-memory FREE barcode search for r = 2 (lengths up to 14), by overlap minimisation.
   Same rules as bc.c (Hawkins et al. 2018 candidates; 2-error FreeDiv decode spheres must be disjoint).
   Keeps k barcodes (k = best valid size + 1) and lets their spheres overlap; a tabu search moves one barcode
   at a time to drive the overlap (number of extra coverings of words) to zero. When it reaches zero the set is
   valid: it is saved and k grows by one.
   Memory per word of ACGT^n: coverage count (2 bytes). Spheres are stored only for the k chosen barcodes.
   The sphere {s : FreeDiv(c, s) <= 2} lies inside the closed two-operation ball (fdtest.c), so it is built from
   that ball with the FreeDiv filter.
   Usage: bc5 n [-init FILE] [-time S] [-seed X] [-out FILE] [-local L] [-global G] [-tabu T] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef unsigned int u32;
typedef unsigned long long u64;

static int N, GCMAX; static u64 NW;
static const char *B = "ACGT";
static unsigned short *CNT; static unsigned char *CAND; static u32 *CL; static long NCL;
#define ISC(w) ((CAND[(w) >> 3] >> ((w) & 7)) & 1)
static u64 RS;
static u64 rn(void) { RS ^= RS << 13; RS ^= RS >> 7; RS ^= RS << 17; return RS; }
static double now(void) { return (double)clock() / CLOCKS_PER_SEC; }
static void dec(u32 x, int *s) { for (int i = N - 1; i >= 0; i--) { s[i] = x & 3; x >>= 2; } }
static int rcb(int b) { return 3 - b; }
static int freediv(const int *a, const int *b) {      /* exact port used in bc.c */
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
static int S[20];
static void cdfs(int L, u32 code) {
  if (L == N) { CAND[code >> 3] |= (unsigned char)(1 << (code & 7)); NCL++; return; }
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
#define HB 16
#define HM ((1u << HB) - 1)
static u32 HK[1u << HB], HS[1u << HB], HV;
static int hins(u32 w) { u32 h = (w * 2654435761u) >> (32 - HB); while (HS[h] == HV) { if (HK[h] == w) return 0; h = (h + 1) & HM; } HS[h] = HV; HK[h] = w; return 1; }

/* exact sphere of c into out; returns size */
static int sphere(u32 c, u32 *out) {
  u32 a[256], b[256]; int cs[20], t[20], k = 0, ka = op1(c, a); dec(c, cs); HV++;
  for (int i = 0; i < ka; i++) { int kb = op1(a[i], b); for (int j = 0; j < kb; j++) { u32 w = b[j]; if (!hins(w)) continue; dec(w, t); if (freediv(cs, t) <= 2) out[k++] = w; } }
  return k;
}
/* number of words of c's sphere that are already covered; stops early above lim */
static int cost_add(u32 c, int lim) {
  u32 a[256], b[256]; int cs[20], t[20], k = 0, ka = op1(c, a); dec(c, cs); HV++;
  for (int i = 0; i < ka; i++) { int kb = op1(a[i], b); for (int j = 0; j < kb; j++) { u32 w = b[j]; if (!CNT[w] || !hins(w)) continue; dec(w, t); if (freediv(cs, t) <= 2 && ++k > lim) return k; } }
  return k;
}
/* chosen set */
#define KMAX 8192
static u32 MW[KMAX], *MS[KMAX]; static int MSZ[KMAX], K; static long OVER;   /* OVER = sum over words of max(0, CNT-1) */
static u32 SPH[65536];
static void add(u32 c) {
  int k = sphere(c, SPH); MS[K] = malloc(sizeof(u32) * k); memcpy(MS[K], SPH, sizeof(u32) * k); MSZ[K] = k; MW[K] = c;
  for (int i = 0; i < k; i++) if (CNT[SPH[i]]++ >= 1) OVER++;
  K++;
}
static void rem(int idx) {
  for (int i = 0; i < MSZ[idx]; i++) if (--CNT[MS[idx][i]] >= 1) OVER--;
  free(MS[idx]); K--; MW[idx] = MW[K]; MS[idx] = MS[K]; MSZ[idx] = MSZ[K];
}
static int ov_of(int idx) { int o = 0; for (int i = 0; i < MSZ[idx]; i++) if (CNT[MS[idx][i]] >= 2) o++; return o; }
static int member(u32 c) { for (int i = 0; i < K; i++) if (MW[i] == c) return 1; return 0; }
static void save(const char *out) {
  FILE *f = fopen(out, "w"); int s[20];
  for (int i = 0; i < K; i++) { dec(MW[i], s); for (int j = 0; j < N; j++) fputc(B[s[j]], f); fputc('\n', f); }
  fclose(f);
}
/* tabu: word -> iteration until which it may not be re-added (small hash map) */
#define TB 20
static u32 TK[1u << TB]; static long TU[1u << TB];
static void tabu_set(u32 w, long until) { u32 h = (w * 2654435761u) >> (32 - TB); TK[h] = w; TU[h] = until; }
static int is_tabu(u32 w, long it) { u32 h = (w * 2654435761u) >> (32 - TB); return TK[h] == w && TU[h] > it; }
static u32 rand_walk(u32 x, int steps) { u32 o[256]; for (int z = 0; z < steps; z++) { int k = op1(x, o); x = o[rn() % (u64)k]; } return x; }

int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: bc5 n [-init FILE] [-time S] [-seed X] [-out FILE] [-local L] [-global G] [-tabu T]\n"); return 1; }
  N = atoi(argv[1]);
  if (N < 5 || N > 14) { fprintf(stderr, "n must be 5..14\n"); return 1; }
  double tlim = 60; const char *init = 0, *out = "best.txt"; int LOC = 300, GLO = 100, TT = 30; RS = (u64)time(0) * 2654435761ULL | 1;
  for (int i = 2; i < argc; i++) {
    if (!strcmp(argv[i], "-time")) tlim = atof(argv[++i]);
    else if (!strcmp(argv[i], "-init")) init = argv[++i];
    else if (!strcmp(argv[i], "-seed")) RS = strtoull(argv[++i], 0, 10) * 0x9E3779B97F4A7C15ULL | 1;
    else if (!strcmp(argv[i], "-out")) out = argv[++i];
    else if (!strcmp(argv[i], "-local")) LOC = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-global")) GLO = atoi(argv[++i]);
    else if (!strcmp(argv[i], "-tabu")) TT = atoi(argv[++i]);
  }
  NW = 1ULL << (2 * N);
  double be = 1e9; for (int x = 0; x < N; x++) { double e = (double)x / N - 0.6; if (e < 0) e = -e; if (e < be - 1e-12) { be = e; GCMAX = x; } }
  CNT = calloc(NW, sizeof(unsigned short)); CAND = calloc(NW / 8 + 1, 1);
  if (!CNT || !CAND) { fprintf(stderr, "out of memory\n"); return 1; }
  cdfs(0, 0); CL = malloc(sizeof(u32) * NCL); { long k = 0; for (u64 w = 0; w < NW; w++) if (ISC(w)) CL[k++] = (u32)w; }
  fprintf(stderr, "n=%d r=2 GCmax=%d candidates=%ld\n", N, GCMAX, NCL);
  if (init) { FILE *f = fopen(init, "r"); char w[64];
    while (f && fscanf(f, "%63s", w) == 1) { u32 x = 0; int ok = (int)strlen(w) == N;
      for (int i = 0; ok && i < N; i++) { const char *p = strchr(B, w[i]); if (!p) ok = 0; else x = x * 4 + (u32)(p - B); }
      if (ok && ISC(x) && !member(x)) add(x); }
    if (f) fclose(f); }
  fprintf(stderr, "init %d barcodes, overlap %ld\n", K, OVER);
  /* greedy fill with zero-cost candidates from a random sample */
  for (long q = 0; q < 200000; q++) { u32 c = CL[rn() % (u64)NCL]; if (!member(c) && cost_add(c, 0) == 0) add(c); }
  int best = OVER == 0 ? K : 0; if (best) save(out);
  fprintf(stderr, "start: %d barcodes, overlap %ld\n", K, OVER);
  double t0 = now(), lastrep = t0; long it = 0, since = 0; long bestover = -1;
  int *ovs = malloc(sizeof(int) * KMAX);
  while (now() - t0 < tlim) {
    if (OVER == 0) {
      if (K > best) { best = K; save(out); fprintf(stderr, "  %d barcodes valid (iter %ld, %.0f s)\n", best, it, now() - t0); }
      /* grow: add the least-overlapping candidate from a large sample */
      u32 bc = 0; int bcost = 1 << 30;
      for (int q = 0; q < 20 * GLO; q++) { u32 c = CL[rn() % (u64)NCL]; if (member(c)) continue; int cst = cost_add(c, bcost - 1); if (cst < bcost) { bcost = cst; bc = c; } }
      add(bc); bestover = OVER; since = 0; continue;
    }
    it++; since++;
    /* remove the member with the largest overlap (random tie-break) */
    int bi = -1, bo = -1, ties = 0;
    for (int i = 0; i < K; i++) { int o = ov_of(i); ovs[i] = o; if (o > bo) { bo = o; bi = i; ties = 1; } else if (o == bo && rn() % (u64)(++ties) == 0) bi = i; }
    u32 x = MW[bi]; rem(bi); tabu_set(x, it + TT + (long)(rn() % (u64)(TT + 1)));
    /* candidates: random walks near the removed barcode and near other overlapping members, plus global samples */
    u32 bc = 0; int bcost = 1 << 30;
    for (int q = 0; q < LOC + GLO; q++) {
      u32 c;
      if (q < LOC / 2) c = rand_walk(x, 1 + (int)(rn() % 4));
      else if (q < LOC) { int j = (int)(rn() % (u64)K); c = rand_walk(MW[j], 2 + (int)(rn() % 4)); }
      else c = CL[rn() % (u64)NCL];
      if (!ISC(c) || c == x || is_tabu(c, it) || member(c)) continue;
      int cst = cost_add(c, bcost); if (cst < bcost || (cst == bcost && (rn() & 1))) { bcost = cst; bc = c; }
    }
    if (bcost == 1 << 30) { add(x); continue; }
    add(bc);
    if (bestover < 0 || OVER < bestover) { bestover = OVER; since = 0; }
    if (since > 20000) {       /* restart from the best valid set plus one */
      while (K) rem(K - 1);
      FILE *f = fopen(out, "r"); char w[64];
      while (f && fscanf(f, "%63s", w) == 1) { u32 y = 0; for (int i = 0; i < N; i++) y = y * 4 + (u32)(strchr(B, w[i]) - B); add(y); }
      if (f) fclose(f);
      bestover = -1; since = 0;
    }
    if (now() - lastrep > 60) { fprintf(stderr, "  .. iter %ld, k=%d, overlap %ld (best overlap at this k %ld), best valid %d (%.0f s)\n", it, K, OVER, bestover, best, now() - t0); lastrep = now(); }
  }
  printf("best %d barcodes (n=%d, r=2) after %ld iterations -> %s\n", best, N, it, out);
  return 0;
}
