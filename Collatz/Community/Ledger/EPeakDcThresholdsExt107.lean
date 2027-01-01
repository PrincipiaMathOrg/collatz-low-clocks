import Collatz.Community.Ledger.EPeakDcThresholdsExt104

/- [lean-e] dc sign thresholds m=856..863 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext105/106 held by tcejvan19 unlanded at claim time, imports landed Ext104 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt107

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m856 : epeakE 2326 856 < (1 + (8 / 3) * (2 / 3) ^ 856) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2326) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2326) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2326 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 855) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 856) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 857) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 856) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m856 {s : ℕ} (hs : 2326 ≤ s) :
    epeakE s 856 < (1 + (8 / 3) * (2 / 3) ^ 856) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m856

theorem dc_neg_of_ge_m856 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 856)) / 16 + G / (64 * 3 ^ 856))
        + epeakE s 856)
    (hs : 2326 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m856

theorem threshold_m857 : epeakE 2329 857 < (1 + (8 / 3) * (2 / 3) ^ 857) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2329) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2329) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2329 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 856) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 857) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 858) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 857) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m857 {s : ℕ} (hs : 2329 ≤ s) :
    epeakE s 857 < (1 + (8 / 3) * (2 / 3) ^ 857) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m857

theorem dc_neg_of_ge_m857 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 857)) / 16 + G / (64 * 3 ^ 857))
        + epeakE s 857)
    (hs : 2329 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m857

theorem threshold_m858 : epeakE 2332 858 < (1 + (8 / 3) * (2 / 3) ^ 858) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2332) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2332) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2332 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 857) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 858) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 859) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 858) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m858 {s : ℕ} (hs : 2332 ≤ s) :
    epeakE s 858 < (1 + (8 / 3) * (2 / 3) ^ 858) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m858

theorem dc_neg_of_ge_m858 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 858)) / 16 + G / (64 * 3 ^ 858))
        + epeakE s 858)
    (hs : 2332 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m858

theorem threshold_m859 : epeakE 2334 859 < (1 + (8 / 3) * (2 / 3) ^ 859) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2334) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2334) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2334 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 858) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 859) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 860) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 859) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m859 {s : ℕ} (hs : 2334 ≤ s) :
    epeakE s 859 < (1 + (8 / 3) * (2 / 3) ^ 859) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m859

theorem dc_neg_of_ge_m859 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 859)) / 16 + G / (64 * 3 ^ 859))
        + epeakE s 859)
    (hs : 2334 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m859

theorem threshold_m860 : epeakE 2337 860 < (1 + (8 / 3) * (2 / 3) ^ 860) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2337) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2337) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2337 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 859) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 860) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 861) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 860) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m860 {s : ℕ} (hs : 2337 ≤ s) :
    epeakE s 860 < (1 + (8 / 3) * (2 / 3) ^ 860) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m860

theorem dc_neg_of_ge_m860 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 860)) / 16 + G / (64 * 3 ^ 860))
        + epeakE s 860)
    (hs : 2337 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m860

theorem threshold_m861 : epeakE 2340 861 < (1 + (8 / 3) * (2 / 3) ^ 861) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2340) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2340) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2340 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 860) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 861) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 862) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 861) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m861 {s : ℕ} (hs : 2340 ≤ s) :
    epeakE s 861 < (1 + (8 / 3) * (2 / 3) ^ 861) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m861

theorem dc_neg_of_ge_m861 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 861)) / 16 + G / (64 * 3 ^ 861))
        + epeakE s 861)
    (hs : 2340 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m861

theorem threshold_m862 : epeakE 2342 862 < (1 + (8 / 3) * (2 / 3) ^ 862) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2342) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2342) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2342 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 861) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 862) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 863) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 862) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m862 {s : ℕ} (hs : 2342 ≤ s) :
    epeakE s 862 < (1 + (8 / 3) * (2 / 3) ^ 862) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m862

theorem dc_neg_of_ge_m862 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 862)) / 16 + G / (64 * 3 ^ 862))
        + epeakE s 862)
    (hs : 2342 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m862

theorem threshold_m863 : epeakE 2345 863 < (1 + (8 / 3) * (2 / 3) ^ 863) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2345) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2345) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2345 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 862) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 863) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 864) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 863) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m863 {s : ℕ} (hs : 2345 ≤ s) :
    epeakE s 863 < (1 + (8 / 3) * (2 / 3) ^ 863) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m863

theorem dc_neg_of_ge_m863 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 863)) / 16 + G / (64 * 3 ^ 863))
        + epeakE s 863)
    (hs : 2345 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m863

end CollatzConjecture.EPeakDcThresholdsExt107
