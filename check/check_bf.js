// Independent brute-force checker for FREE barcode sets (port of freebarcodes
// editmeasures.free_divergence and generate.possible_barcode_iterator, written separately from bc.c).
// For every word s in {ACGT}^n it counts barcodes b with FreeDiv(b, s) <= r; the set is valid iff
// that count is never above 1. Also checks every barcode against the candidate rules.
// usage: node check_bf.js FILE r
const fs = require('fs');
const [file, rs] = process.argv.slice(2);
const r = parseInt(rs, 10);
const bcs = fs.readFileSync(file, 'utf8').split(/\s+/).filter(Boolean);
const n = bcs[0].length;
const rc = { A: 'T', C: 'G', G: 'C', T: 'A' };
const revcomp = s => s.split('').reverse().map(c => rc[c]).join('');

function freeDiv(s1, s2) {
  const m = s1.length + 1, M = [];
  for (let i = 0; i < m; i++) { M.push(new Array(m).fill(0)); M[i][0] = i; M[0][i] = i; }
  for (let i = 1; i < m - 1; i++) for (let j = 1; j < m - 1; j++)
    M[i][j] = Math.min(M[i-1][j-1] + (s1[i-1] === s2[j-1] ? 0 : 1), M[i-1][j] + 1, M[i][j-1] + 1);
  for (let i = 1; i < m - 1; i++)
    M[m-1][i] = Math.min(M[m-2][i-1] + (s1[m-2] === s2[i-1] ? 0 : 1), M[m-2][i] + 1, M[m-1][i-1]);
  for (let i = 1; i < m - 1; i++)
    M[i][m-1] = Math.min(M[i-1][m-2] + (s1[i-1] === s2[m-2] ? 0 : 1), M[i-1][m-1], M[i][m-2] + 1);
  M[m-1][m-1] = Math.min(M[m-2][m-2] + (s1[m-2] === s2[m-2] ? 0 : 1), M[m-2][m-1], M[m-1][m-2]);
  return M[m-1][m-1];
}

// candidate rules, as in possible_barcode_iterator (applied while extending the prefix)
let GCmax = 0, bestErr = 1e9;
for (let x = 0; x < n; x++) { const e = Math.abs(x / n - 0.6); if (e < bestErr) { bestErr = e; GCmax = x; } }
function okCandidate(seq) {
  for (let L = 2; L < n; L++) {
    const prev = seq.slice(0, L); let bad = '';
    if (prev[L-2] === prev[L-1]) { bad += prev[L-1]; if (prev[L-1] === 'G') bad += 'C'; }
    const at = [...prev].filter(c => c === 'A' || c === 'T').length, gc = L - at;
    if (at === GCmax) bad += 'AT'; else if (gc === GCmax) bad += 'CG';
    for (let i = 0; i < L - 4; i++) if (revcomp(prev.slice(i + 1, i + 3)) === prev.slice(L - 2)) bad += revcomp(prev[i]);
    if (bad.includes(seq[L])) return false;
  }
  return true;
}

const badRule = bcs.filter(b => !okCandidate(b));
if (new Set(bcs).size !== bcs.length) { console.log('FAIL: duplicate barcodes'); process.exit(1); }
const total = 4 ** n, letters = 'ACGT';
let worst = 0, worstWord = '';
for (let x = 0; x < total; x++) {
  let s = '', y = x; for (let i = 0; i < n; i++) { s = letters[y & 3] + s; y >>= 2; }
  let c = 0;
  for (const b of bcs) if (freeDiv(b, s) <= r && ++c > 1) break;
  if (c > worst) { worst = c; worstWord = s; }
  if (c > 1) break;
}
if (worst > 1) console.log(`FAIL: word ${worstWord} is within ${r} of two barcodes`);
else console.log(`OK (brute force): ${bcs.length} barcodes, length ${n}, ${r}-error decode spheres disjoint over all ${total} words; candidate rules ${badRule.length ? 'BROKEN by ' + badRule.length : 'hold'}`);
