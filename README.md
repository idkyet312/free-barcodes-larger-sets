# Larger FREE error-correcting DNA barcode sets, lengths 6–14 (2026-12-14)

FREE barcodes (Hawkins, Jones, Finkelstein & Press, "Indel-correcting DNA barcodes for high-throughput sequencing",
PNAS 115 (2018) E6217–E6226, doi:10.1073/pnas.1802640115) correct substitutions, insertions and deletions, and
take into account that the bases after a barcode are unknown. The lists that come with the paper
([hawkjo/freebarcodes](https://github.com/hawkjo/freebarcodes), folder `barcodes/`) were built greedily.

This repository gives larger sets that follow **exactly the same rules**, for every length tried:

| length | errors corrected | published list (largest of `barcodes/` and `barcodes/alt_lists/`) | new | gain |
|---|---|---|---|---|
| 6  | 1 | 27      | **33**      | +22% |
| 7  | 1 | 67      | **81**      | +21% |
| 8  | 1 | 213     | **243**     | +14% |
| 9  | 1 | 554     | **620**     | +12% |
| 10 | 1 | 1,903   | **2,039**   | +7.1% |
| 11 | 1 | 6,161   | **6,505**   | +5.6% |
| 12 | 1 | 17,258 (alt list) | **18,011** | +4.4% |
| 13 | 1 | 56,736  | **58,457**  | +3.0% |
| 14 | 1 | 157,197 | **160,725** | +2.2% |
| 6  | 2 | 2       | **3**       | |
| 7  | 2 | 4       | **5**       | |
| 8  | 2 | 7       | **8**       | |
| 9  | 2 | 12      | **15**      | +25% |
| 10 | 2 | 32 (alt list) | **34** | +6% |
| 11 | 2 | 75      | **78**      | +4.0% |
| 12 | 2 | 179     | **184**     | +2.8% |
| 13 | 2 | 468     | **471**     | +0.6% |
| 14 | 2 | 1,156   | **1,159**   | +0.3% |

The files are `sets/free_n<length>_r<errors>_M<size>.txt`, one barcode per line, the same format as the published
lists. Lengths 15–16 (1 error) and 15–18 (2 errors) were not attempted. The searches were still finding improvements
when they were stopped, so these sizes are not the limit.

## The rules
A barcode must be a candidate as defined by `possible_barcode_iterator` in freebarcodes (`generate.py`):
- its AT count and its GC count are each at most GCmax, the value x in 0..n−1 nearest to 0.6·n;
- no homopolymer triplet (AAA, CCC, GGG, TTT) and no GGC;
- the reverse-complement 3-mer rule of that function (guards against hairpins).

A set corrects r errors when the decode spheres {s ∈ {A,C,G,T}^n : FreeDiv(b, s) ≤ r} of its barcodes are pairwise
disjoint, where FreeDiv is the FREE divergence of the paper (`editmeasures.pyx`, `free_divergence`).

## Verification
Two checkers, written separately:
- `check/bc.c` (C): checks every barcode against the candidate rules and builds every decode sphere
  (all words within r FREE operations, kept if FreeDiv ≤ r), and checks that no word is in two spheres.
  Lengths up to 14. Every published list in `barcodes/` and `barcodes/alt_lists/` that we tried passes it, so its
  rules agree with freebarcodes.
- `check/check_bf.js` (Node): brute force. For every word in {A,C,G,T}^n it counts the barcodes within FreeDiv r.
  Feasible up to length 8.

```
cc -O2 -o bc check/bc.c
./bc check 14 1 sets/free_n14_r1_M160725.txt
OK: 160725 barcodes, length 14, 1-error FREE spheres disjoint, all candidate rules hold
node check/check_bf.js sets/free_n8_r1_M243.txt 1
OK (brute force): 243 barcodes, length 8, 1-error decode spheres disjoint over all 65536 words; candidate rules hold
```

All eighteen files pass `bc check`. The files for lengths 6–8 also pass `check_bf.js`.

## How they were found
Iterated local search for maximum independent set, in the style of Andrade, Resende & Werneck (2012): repeatedly
take one barcode out and put two in where that fits, with random perturbations and an undo step. The published
lists were the starting points.
- `search/bc2.c` stores every candidate's decode sphere. It is limited by memory to length 10 (1 error) and length 8 (2 errors).
  It found the 2-error sets for lengths 6–8 and the length-6 set.
- `search/bc4.c` is bc2 with 64-bit sizes, for 2 errors at lengths 9–10 (about 1 GB and 7 GB). It found the
  2-error sets for lengths 9 and 10 in 20–25 minute runs.
- `search/bc5.c` (2 errors, lengths up to 14) keeps one more barcode than the best valid set, lets the decode
  spheres overlap, and moves one barcode at a time (tabu search) until no word is covered twice. Only a coverage
  count per word (2 bytes) and the spheres of the chosen barcodes are stored. It found the 2-error sets for
  lengths 11–14 in 30-minute runs. On lengths 8–10 it matches bc2/bc4 (8, 15, and 33 against 34).
- `search/bc3.c` (1 error only, lengths up to 15) stores just a few bytes per word: about 1.3 GB at length 14. For one
  error the decode sphere is exactly the set of words one FREE operation away, and the operations are symmetric,
  so two barcodes clash exactly when they are within two operations. `bc3 n 1 -selftest` checks this (every word
  up to length 7, a random sample at larger lengths). It found the 1-error sets for lengths 7–14 in runs of 15–20 minutes on a 6-core desktop.

```
cc -O2 -o bc3 search/bc3.c
./bc3 14 1 -init barcodes14-1.txt -time 900 -out my14.txt
```

The search is randomised, so a rerun will give a different set, which may be a different size.

## Credit
Brynn Bates. The search and checking programs were written with Claude (Anthropic). The barcode rules and the
FREE divergence come from Hawkins et al. (2018) and their freebarcodes package. The code here is a separate
implementation in C and JavaScript, and none of their code is included.
