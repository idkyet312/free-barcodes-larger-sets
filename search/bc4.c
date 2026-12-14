/* bc4: bc2 with 64-bit sizes and a sized sphere buffer, for r = 2 at n = 9..10.
   bc2: FREE-divergence barcode packing by iterated local search with (1,2)-swaps
   (in the style of Andrade-Resende-Werneck for maximum independent set).
   Same rules as bc.c (Hawkins et al. 2018 candidates, disjoint FreeDiv decode spheres).
   Spheres of all candidates and the inverse index are precomputed (fine for r = 1, n <= 10).
   Usage: bc2 n r [-init FILE] [-time S] [-seed X] [-out FILE] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int N, R, GCMAX; static long long NW;
static const char *B = "ACGT";
static long long enc(const int *s) { long long x = 0; for (int i = 0; i < N; i++) x = x * 4 + s[i]; return x; }
static void dec(long long x, int *s) { for (int i = N - 1; i >= 0; i--) { s[i] = x & 3; x >>= 2; } }
static int rcb(int b) { return 3 - b; }

static int freediv(const int *a, const int *b) {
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
static int is_candidate(const int *s) {
  for (int L = 2; L < N; L++) {
    int bad[4] = {0}, at = 0, gc = 0;
    if (s[L-2] == s[L-1]) { bad[s[L-1]] = 1; if (s[L-1] == 2) bad[1] = 1; }
    for (int i = 0; i < L; i++) { if (s[i] == 0 || s[i] == 3) at++; else gc++; }
    if (at == GCMAX) bad[0] = bad[3] = 1; else if (gc == GCMAX) bad[1] = bad[2] = 1;
    for (int i = 0; i < L - 4; i++) if (rcb(s[i+2]) == s[L-2] && rcb(s[i+1]) == s[L-1]) bad[rcb(s[i])] = 1;
    if (bad[s[L]]) return 0;
  }
  return 1;
}
static int *STAMP, STV; static int *TMP, TMPN;
static void sph_rec(int *s, int depth, const int *c) {
  long long x = enc(s);
  if (STAMP[x] != STV) { STAMP[x] = STV; if (freediv(c, s) <= R) TMP[TMPN++] = (int)x; }
  if (depth == R) return;
  int t[20], i, b, j;
  for (i = 0; i < N; i++) for (b = 0; b < 4; b++) if (b != s[i]) { memcpy(t, s, sizeof(int) * N); t[i] = b; sph_rec(t, depth + 1, c); }
  for (i = 0; i < N - 1; i++) for (b = 0; b < 4; b++) { for (j = 0; j < i; j++) t[j] = s[j]; for (j = i; j < N - 1; j++) t[j] = s[j+1]; t[N-1] = b; sph_rec(t, depth + 1, c); }
  for (i = 0; i < N; i++) for (b = 0; b < 4; b++) { for (j = 0; j < i; j++) t[j] = s[j]; t[i] = b; for (j = i + 1; j < N; j++) t[j] = s[j-1]; sph_rec(t, depth + 1, c); }
}

static int NC; static int *CW;               /* candidate words */
static long long *SO; static int *SD;             /* sphere CSR per candidate */
static long long *IO; static int *ID;             /* inverse: word -> candidates containing it */
static int *OWN;                             /* word -> chosen candidate or -1 */
static unsigned char *IN;
static int *SOL, NS, *POS;                   /* solution list and positions */
static unsigned long long RS;
static unsigned long long rn(void) { RS ^= RS << 13; RS ^= RS >> 7; RS ^= RS << 17; return RS; }

static void add(int c) { for (long long k = SO[c]; k < SO[c+1]; k++) OWN[SD[k]] = c; IN[c] = 1; POS[c] = NS; SOL[NS++] = c; }
static void del(int c) { for (long long k = SO[c]; k < SO[c+1]; k++) OWN[SD[k]] = -1; IN[c] = 0; int p = POS[c]; SOL[p] = SOL[--NS]; POS[SOL[p]] = p; }
/* tightness: number of distinct chosen candidates meeting c's sphere (0, 1, or 2 meaning >= 2); *who = the one */
static int tight(int c, int *who) {
  int w = -1;
  for (long long k = SO[c]; k < SO[c+1]; k++) { int o = OWN[SD[k]]; if (o >= 0 && o != c) { if (w < 0) w = o; else if (o != w) return 2; } }
  *who = w; return w < 0 ? 0 : 1;
}
static int *MK, MKV;
static int conflict(int a, int b) {
  MKV++; for (long long k = SO[a]; k < SO[a+1]; k++) MK[SD[k]] = MKV;
  for (long long k = SO[b]; k < SO[b+1]; k++) if (MK[SD[k]] == MKV) return 1;
  return 0;
}
static int *NBM, NBV, *NBL, NBN;
static void nbrs(int c) {        /* candidates whose spheres meet c's sphere */
  NBV++; NBN = 0;
  for (long long k = SO[c]; k < SO[c+1]; k++) { int w = SD[k]; for (long long q = IO[w]; q < IO[w+1]; q++) { int v = ID[q]; if (v != c && NBM[v] != NBV) { NBM[v] = NBV; NBL[NBN++] = v; } } }
}
static void shuffle(int *a, int n) { for (int i = n - 1; i > 0; i--) { int j = rn() % (i + 1), t = a[i]; a[i] = a[j]; a[j] = t; } }

/* local search: (1,2)-swaps until none; returns number of improvements */
static int *L1, *ORD;
static int local_search(void) {
  int imp = 0, again = 1;
  while (again) {
    again = 0;
    memcpy(ORD, SOL, sizeof(int) * NS); int ns0 = NS; shuffle(ORD, ns0);
    for (int t = 0; t < ns0; t++) {
      int x = ORD[t]; if (!IN[x]) continue;
      nbrs(x); int nl = 0, who;
      for (int i = 0; i < NBN; i++) { int v = NBL[i]; if (!IN[v] && tight(v, &who) == 1 && who == x) L1[nl++] = v; }
      if (nl < 2) continue;
      shuffle(L1, nl);
      int done = 0;
      for (int i = 0; i < nl && !done; i++) for (int j = i + 1; j < nl && !done; j++) if (!conflict(L1[i], L1[j])) {
        del(x); add(L1[i]); add(L1[j]); done = 1;
        for (int q = 0; q < nl; q++) if (!IN[L1[q]] && tight(L1[q], &who) == 0) add(L1[q]);
      }
      if (done) { imp++; again = 1; }
    }
  }
  return imp;
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: bc2 n r [-init FILE] [-time S] [-seed X] [-out FILE]\n"); return 1; }
  N = atoi(argv[1]); R = atoi(argv[2]);
  double tlim = 60; const char *init = 0, *out = "best.txt"; RS = (unsigned long long)time(0) * 2654435761ULL | 1;
  for (int i = 3; i < argc; i++) {
    if (!strcmp(argv[i], "-time")) tlim = atof(argv[++i]);
    else if (!strcmp(argv[i], "-init")) init = argv[++i];
    else if (!strcmp(argv[i], "-seed")) RS = strtoull(argv[++i], 0, 10) * 0x9E3779B97F4A7C15ULL | 1;
    else if (!strcmp(argv[i], "-out")) out = argv[++i];
  }
  NW = 1L << (2 * N);
  double be = 1e9; for (int x = 0; x < N; x++) { double e = (double)x / N - 0.6; if (e < 0) e = -e; if (e < be - 1e-12) { be = e; GCMAX = x; } }
  STAMP = calloc(NW, sizeof(int)); STV = 0; TMP = malloc(sizeof(int) * 2000000);
  int *cidx = malloc(sizeof(int) * NW), s[20];
  CW = malloc(sizeof(int) * NW); NC = 0;
  for (long long x = 0; x < NW; x++) { dec(x, s); if (is_candidate(s)) { cidx[x] = NC; CW[NC++] = (int)x; } else cidx[x] = -1; }
  /* spheres */
  SO = malloc(sizeof(long long) * (NC + 1)); long long cap, tot = 0; { dec(CW[0], s); STV++; TMPN = 0; sph_rec(s, 0, s); cap = (long long)NC * (TMPN + TMPN / 4 + 64); } SD = malloc(sizeof(int) * cap);
  for (int c = 0; c < NC; c++) {
    dec(CW[c], s); STV++; TMPN = 0; sph_rec(s, 0, s);
    if (tot + TMPN > cap) { cap = cap + cap / 4 + TMPN; SD = realloc(SD, sizeof(int) * cap); }
    SO[c] = tot; memcpy(SD + tot, TMP, sizeof(int) * TMPN); tot += TMPN;
  }
  SO[NC] = tot;
  IO = calloc(NW + 1, sizeof(long long)); for (long long k = 0; k < tot; k++) IO[SD[k] + 1]++;
  for (long long w = 0; w < NW; w++) IO[w+1] += IO[w];
  ID = malloc(sizeof(int) * tot); long long *fill = malloc(sizeof(long long) * NW); memcpy(fill, IO, sizeof(long long) * NW);
  for (int c = 0; c < NC; c++) for (long long k = SO[c]; k < SO[c+1]; k++) ID[fill[SD[k]]++] = c;
  free(fill);
  fprintf(stderr, "n=%d r=%d GCmax=%d candidates=%d sphere words=%lld\n", N, R, GCMAX, NC, tot);
  OWN = malloc(sizeof(int) * NW); for (long long w = 0; w < NW; w++) OWN[w] = -1;
  IN = calloc(NC, 1); SOL = malloc(sizeof(int) * NC); POS = malloc(sizeof(int) * NC); NS = 0;
  MK = calloc(NW, sizeof(int)); NBM = calloc(NC, sizeof(int)); NBL = malloc(sizeof(int) * NC);
  L1 = malloc(sizeof(int) * NC); ORD = malloc(sizeof(int) * NC);
  int who;
  if (init) { FILE *f = fopen(init, "r"); char w[64]; while (f && fscanf(f, "%63s", w) == 1) { long long x = 0; int ok = (int)strlen(w) == N; for (int i = 0; ok && i < N; i++) { const char *p = strchr(B, w[i]); if (!p) ok = 0; else x = x * 4 + (p - B); } if (ok && cidx[x] >= 0 && tight(cidx[x], &who) == 0) add(cidx[x]); } if (f) fclose(f); }
  { int *o = malloc(sizeof(int) * NC); for (int c = 0; c < NC; c++) o[c] = c; shuffle(o, NC); for (int c = 0; c < NC; c++) if (!IN[o[c]] && tight(o[c], &who) == 0) add(o[c]); free(o); }
  fprintf(stderr, "start %d\n", NS);
  local_search();
  int best = NS, *bestS = malloc(sizeof(int) * NC); memcpy(bestS, SOL, sizeof(int) * NS);
  fprintf(stderr, "after local search %d\n", NS);
  int *chg = malloc(sizeof(int) * NC), *saved = malloc(sizeof(int) * NC);
  clock_t t0 = clock(); long long it = 0;
  while ((double)(clock() - t0) / CLOCKS_PER_SEC < tlim) {
    it++;
    int before = NS; memcpy(saved, SOL, sizeof(int) * NS);
    /* perturb: force in 1 (sometimes 2) random non-solution candidates near a random solution vertex */
    int k = (rn() % 8 == 0) ? 2 : 1;
    for (int q = 0; q < k; q++) {
      int x = SOL[rn() % NS]; nbrs(x); if (!NBN) continue;
      int v = NBL[rn() % NBN]; if (IN[v]) continue;
      int nr = 0; for (long long kk = SO[v]; kk < SO[v+1]; kk++) { int o = OWN[SD[kk]]; if (o >= 0) { int dup = 0; for (int z = 0; z < nr; z++) if (chg[z] == o) dup = 1; if (!dup) chg[nr++] = o; } }
      for (int z = 0; z < nr; z++) del(chg[z]);
      add(v);
      for (int z = 0; z < nr; z++) { nbrs(chg[z]); shuffle(NBL, NBN); for (int i = 0; i < NBN; i++) if (!IN[NBL[i]] && tight(NBL[i], &who) == 0) add(NBL[i]); }
    }
    local_search();
    if (NS > best) { best = NS; memcpy(bestS, SOL, sizeof(int) * NS);
      fprintf(stderr, "  %d barcodes (iter %lld, %.0f s)\n", best, it, (double)(clock() - t0) / CLOCKS_PER_SEC);
      FILE *f = fopen(out, "w"); for (int i = 0; i < best; i++) { dec(CW[bestS[i]], s); for (int j = 0; j < N; j++) fputc(B[s[j]], f); fputc('\n', f); } fclose(f); }
    /* acceptance: keep if not worse; if worse, keep with small probability, else restore */
    if (NS < before && (rn() % 1000) >= 20) {
      while (NS) del(SOL[NS - 1]);
      for (int i = 0; i < before; i++) add(saved[i]);
    }
    if (NS < best - 3) { while (NS) del(SOL[NS - 1]); for (int i = 0; i < best; i++) add(bestS[i]); }
  }
  if (best == NS || 1) { FILE *f = fopen(out, "w"); for (int i = 0; i < best; i++) { dec(CW[bestS[i]], s); for (int j = 0; j < N; j++) fputc(B[s[j]], f); fputc('\n', f); } fclose(f); }
  printf("best %d barcodes (n=%d, r=%d) after %lld iterations -> %s\n", best, N, R, it, out);
  return 0;
}
