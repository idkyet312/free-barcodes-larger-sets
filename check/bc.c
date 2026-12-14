/* bc: FREE-divergence DNA barcode sets (Hawkins et al., PNAS 2018), packing search.
   A set of length-n barcodes corrects r errors iff the decode spheres
   {s in {A,C,G,T}^n : FreeDiv(b, s) <= r} are pairwise disjoint.
   Candidates follow freebarcodes/generate.py exactly: AT and GC counts <= GCmax
   (GCmax = x in 0..n-1 nearest 0.6 n), no homopolymer triplet, no GGC, and the
   rev-comp 3-mer rule of possible_barcode_iterator.
   Usage:
     bc check n r FILE           validate a barcode list (candidate rules + disjoint spheres)
     bc search n r [-init FILE] [-time S] [-seed X] [-out FILE]
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static int N, R, GCMAX;
static long NW;                 /* 4^n */
static unsigned char *ISCAND;
static int *OWNER;              /* chosen barcode index covering word, or -1 */
static int *STAMP, STAMPV = 0;  /* dedupe marks */
static const char *B = "ACGT";

static long enc(const int *s) { long x = 0; for (int i = 0; i < N; i++) x = x * 4 + s[i]; return x; }
static void dec(long x, int *s) { for (int i = N - 1; i >= 0; i--) { s[i] = x & 3; x >>= 2; } }
static int rc(int b) { return 3 - b; }   /* A=0 C=1 G=2 T=3: complement = 3 - b */

/* exact port of editmeasures.free_divergence */
static int freediv(const int *a, const int *b) {
  int n = N + 1, M[20][20], i, j, dg;
  for (i = 0; i < n; i++) { M[0][i] = i; M[i][0] = i; }
  for (i = 1; i < n - 1; i++) for (j = 1; j < n - 1; j++) {
    dg = M[i-1][j-1] + (a[i-1] != b[j-1]);
    int m = dg; if (M[i-1][j] + 1 < m) m = M[i-1][j] + 1; if (M[i][j-1] + 1 < m) m = M[i][j-1] + 1; M[i][j] = m;
  }
  for (i = 1; i < n - 1; i++) {
    dg = M[n-2][i-1] + (a[n-2] != b[i-1]);
    int m = dg; if (M[n-2][i] + 1 < m) m = M[n-2][i] + 1; if (M[n-1][i-1] < m) m = M[n-1][i-1]; M[n-1][i] = m;
  }
  for (i = 1; i < n - 1; i++) {
    dg = M[i-1][n-2] + (a[i-1] != b[n-2]);
    int m = dg; if (M[i-1][n-1] < m) m = M[i-1][n-1]; if (M[i][n-2] + 1 < m) m = M[i][n-2] + 1; M[i][n-1] = m;
  }
  dg = M[n-2][n-2] + (a[n-2] != b[n-2]);
  int m = dg; if (M[n-2][n-1] < m) m = M[n-2][n-1]; if (M[n-1][n-2] < m) m = M[n-1][n-2];
  return m;
}

/* candidate rule, port of possible_barcode_iterator (applied to a full word) */
static int is_candidate(const int *s) {
  int at = 0, gc = 0;
  for (int L = 2; L < N; L++) {          /* choosing base s[L] given prefix s[0..L-1] */
    int bad[4] = {0};
    if (s[L-2] == s[L-1]) { bad[s[L-1]] = 1; if (s[L-1] == 2) bad[1] = 1; }
    at = 0; gc = 0; for (int i = 0; i < L; i++) { if (s[i] == 0 || s[i] == 3) at++; else gc++; }
    if (at == GCMAX) { bad[0] = bad[3] = 1; }
    else if (gc == GCMAX) { bad[1] = bad[2] = 1; }
    for (int i = 0; i < L - 4; i++) {
      /* dna_rev_comp(prev[i+1:i+3]) == prev[-2:]  ->  ban rev_comp(prev[i]) */
      if (rc(s[i+2]) == s[L-2] && rc(s[i+1]) == s[L-1]) bad[rc(s[i])] = 1;
    }
    if (bad[s[L]]) return 0;
  }
  /* the iterator enforces counts only on prefixes; final word counts can equal GCMAX+... check as generator does */
  return 1;
}

/* sphere of radius R around word c: words reachable with <= R FREE edit ops, filtered by freediv */
static long *SPH; static int SPHCAP;
static int sph_n;
static void sph_rec(int *s, int depth, const int *c) {
  long x = enc(s);
  if (STAMP[x] != STAMPV) { STAMP[x] = STAMPV; if (freediv(c, s) <= R) { if (sph_n == SPHCAP) { SPHCAP *= 2; SPH = realloc(SPH, sizeof(long) * SPHCAP); } SPH[sph_n++] = x; } }
  if (depth == R) return;
  int t[20], i, b, j;
  for (i = 0; i < N; i++) for (b = 0; b < 4; b++) if (b != s[i]) { memcpy(t, s, sizeof(int) * N); t[i] = b; sph_rec(t, depth + 1, c); }
  for (i = 0; i < N - 1; i++) for (b = 0; b < 4; b++) {           /* delete i, fill end */
    for (j = 0; j < i; j++) t[j] = s[j]; for (j = i; j < N - 1; j++) t[j] = s[j+1]; t[N-1] = b; sph_rec(t, depth + 1, c);
  }
  for (i = 0; i < N; i++) for (b = 0; b < 4; b++) {               /* insert before i, truncate */
    for (j = 0; j < i; j++) t[j] = s[j]; t[i] = b; for (j = i + 1; j < N; j++) t[j] = s[j-1]; sph_rec(t, depth + 1, c);
  }
}
static int sphere(long cw, long *out_unused) {
  int c[20]; dec(cw, c); STAMPV++; sph_n = 0; sph_rec(c, 0, c); (void)out_unused; return sph_n;
}

static void setup(void) {
  NW = 1L << (2 * N);
  double best = 1e9; GCMAX = 0;
  for (int x = 0; x < N; x++) { double e = (double)x / N - 0.6; if (e < 0) e = -e; if (e < best - 1e-12) { best = e; GCMAX = x; } }
  ISCAND = malloc(NW); OWNER = malloc(sizeof(int) * NW); STAMP = calloc(NW, sizeof(int));
  SPHCAP = 1 << 16; SPH = malloc(sizeof(long) * SPHCAP);
  long nc = 0; int s[20];
  for (long x = 0; x < NW; x++) { dec(x, s); ISCAND[x] = (unsigned char)is_candidate(s); nc += ISCAND[x]; OWNER[x] = -1; }
  fprintf(stderr, "n=%d r=%d GCmax=%d candidates=%ld\n", N, R, GCMAX, nc);
}

static long parse(const char *w) { long x = 0; for (int i = 0; i < N; i++) { const char *p = strchr(B, w[i]); if (!p) return -1; x = x * 4 + (p - B); } return x; }

/* ---------- packing state ---------- */
static long *CH; static int NCH;     /* chosen barcodes */
static int is_free(long cw) {        /* sphere of cw has no owned word */
  int k = sphere(cw, 0);
  for (int i = 0; i < k; i++) if (OWNER[SPH[i]] >= 0) return 0;
  return 1;
}
static void put(long cw) { int k = sphere(cw, 0); for (int i = 0; i < k; i++) OWNER[SPH[i]] = NCH; CH[NCH++] = cw; }
static void take(int idx) {          /* remove chosen idx (swap with last) */
  int k = sphere(CH[idx], 0); for (int i = 0; i < k; i++) OWNER[SPH[i]] = -1;
  NCH--; if (idx != NCH) { CH[idx] = CH[NCH]; k = sphere(CH[idx], 0); for (int i = 0; i < k; i++) OWNER[SPH[i]] = idx; }
}
static unsigned long long RS;
static unsigned long long rn(void) { RS ^= RS << 13; RS ^= RS >> 7; RS ^= RS << 17; return RS; }

/* candidates whose sphere meets the sphere of cw: union of spheres of its sphere words */
static long *NB; static int NBN, NBCAP;
static int *NBSTAMP_LOCAL;
static void neighbours(long cw) {
  int k = sphere(cw, 0); long *mine = malloc(sizeof(long) * k); memcpy(mine, SPH, sizeof(long) * k);
  static int *mark = 0; static int markv = 0; if (!mark) mark = calloc(NW, sizeof(int)); markv++;
  NBN = 0;
  for (int i = 0; i < k; i++) {
    int k2 = sphere(mine[i], 0);
    for (int j = 0; j < k2; j++) { long y = SPH[j]; if (ISCAND[y] && mark[y] != markv) { mark[y] = markv; if (NBN == NBCAP) { NBCAP = NBCAP ? 2 * NBCAP : 4096; NB = realloc(NB, sizeof(long) * NBCAP); } NB[NBN++] = y; } }
  }
  free(mine); (void)NBSTAMP_LOCAL;
}

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: bc check n r FILE | bc search n r [-init FILE] [-time S] [-seed X] [-out FILE]\n"); return 1; }
  N = atoi(argv[2]); R = atoi(argv[3]);
  if (N < 3 || N > 14 || (N > 13 && strcmp(argv[1], "check"))) { fprintf(stderr, "n must be 3..13 (14 for check)\n"); return 1; }
  setup();
  CH = malloc(sizeof(long) * NW / 4 + 16); NCH = 0;
  if (!strcmp(argv[1], "check")) {
    FILE *f = fopen(argv[4], "r"); char w[64]; int cnt = 0, bad = 0;
    while (f && fscanf(f, "%63s", w) == 1) {
      long x = (int)strlen(w) == N ? parse(w) : -1;
      if (x < 0) { printf("FAIL: bad word %s\n", w); return 1; }
      if (!ISCAND[x]) { printf("note: %s breaks a candidate rule\n", w); bad++; }
      int k = sphere(x, 0);
      for (int i = 0; i < k; i++) if (OWNER[SPH[i]] >= 0) { printf("FAIL: spheres of %s and word #%d overlap\n", w, OWNER[SPH[i]] + 1); return 1; }
      for (int i = 0; i < k; i++) OWNER[SPH[i]] = cnt;
      cnt++;
    }
    printf("OK: %d barcodes, length %d, %d-error FREE spheres disjoint%s\n", cnt, N, R, bad ? " (some break candidate rules)" : ", all candidate rules hold");
    return 0;
  }
  /* search */
  double tlim = 60; const char *init = 0, *out = "best.txt"; RS = (unsigned long long)time(0) * 2654435761ULL + 1;
  for (int i = 4; i < argc; i++) {
    if (!strcmp(argv[i], "-time")) tlim = atof(argv[++i]);
    else if (!strcmp(argv[i], "-init")) init = argv[++i];
    else if (!strcmp(argv[i], "-seed")) RS = strtoull(argv[++i], 0, 10) * 0x9E3779B97F4A7C15ULL + 1;
    else if (!strcmp(argv[i], "-out")) out = argv[++i];
  }
  if (init) { FILE *f = fopen(init, "r"); char w[64]; while (f && fscanf(f, "%63s", w) == 1) { long x = parse(w); if (x >= 0 && ISCAND[x] && is_free(x)) put(x); } if (f) fclose(f); }
  /* complete greedily in random order */
  long *cl = malloc(sizeof(long) * NW); long ncl = 0;
  for (long x = 0; x < NW; x++) if (ISCAND[x]) cl[ncl++] = x;
  for (long i = ncl - 1; i > 0; i--) { long j = rn() % (i + 1); long t = cl[i]; cl[i] = cl[j]; cl[j] = t; }
  for (long i = 0; i < ncl; i++) if (OWNER[cl[i]] < 0 && is_free(cl[i])) put(cl[i]);
  int best = NCH; fprintf(stderr, "start: %d barcodes\n", NCH);
  long *bestset = malloc(sizeof(long) * NW / 4 + 16); memcpy(bestset, CH, sizeof(long) * NCH);
  clock_t t0 = clock(); long it = 0;
  long *added = malloc(sizeof(long) * 4096);
  while ((double)(clock() - t0) / CLOCKS_PER_SEC < tlim) {
    it++;
    /* perturb: force in a random candidate near a random chosen barcode, evict conflicts, refill neighbourhood */
    int bi = rn() % NCH; long b = CH[bi];
    neighbours(b);
    long x = NB[rn() % NBN];
    if (OWNER[x] >= 0 && CH[OWNER[x]] == x) continue;
    int k = sphere(x, 0); long *xs = malloc(sizeof(long) * k); memcpy(xs, SPH, sizeof(long) * k);
    long ev[256]; int nev = 0;
    for (int i = 0; i < k; i++) { int o = OWNER[xs[i]]; if (o >= 0) { long cw = CH[o]; int dup = 0; for (int j = 0; j < nev; j++) if (ev[j] == cw) dup = 1; if (!dup && nev < 256) ev[nev++] = cw; } }
    free(xs);
    for (int j = 0; j < nev; j++) { for (int q = 0; q < NCH; q++) if (CH[q] == ev[j]) { take(q); break; } }
    put(x);
    int nadd = 0;
    for (int j = 0; j < nev; j++) {           /* refill around evicted barcodes */
      neighbours(ev[j]);
      for (int q = NBN - 1; q > 0; q--) { int z = rn() % (q + 1); long t = NB[q]; NB[q] = NB[z]; NB[z] = t; }
      for (int q = 0; q < NBN; q++) if (OWNER[NB[q]] < 0 && is_free(NB[q])) { put(NB[q]); if (nadd < 4096) added[nadd++] = NB[q]; }
    }
    if (NCH < best - 0) {
      /* worse: undo with probability (keep small downhill moves sometimes) */
      if (NCH < best - 1 || (rn() % 100) >= 5) {
        for (int j = 0; j < nadd; j++) for (int q = 0; q < NCH; q++) if (CH[q] == added[j]) { take(q); break; }
        for (int q = 0; q < NCH; q++) if (CH[q] == x) { take(q); break; }
        for (int j = 0; j < nev; j++) if (is_free(ev[j])) put(ev[j]);
      }
    }
    if (NCH > best) { best = NCH; memcpy(bestset, CH, sizeof(long) * NCH); fprintf(stderr, "  %d barcodes (iter %ld, %.0f s)\n", best, it, (double)(clock() - t0) / CLOCKS_PER_SEC);
      FILE *f = fopen(out, "w"); int s[20]; for (int i = 0; i < best; i++) { dec(bestset[i], s); for (int j = 0; j < N; j++) fputc(B[s[j]], f); fputc('\n', f); } fclose(f); }
  }
  printf("best %d barcodes (n=%d, r=%d) after %ld moves -> %s\n", best, N, R, it, out);
  return 0;
}
