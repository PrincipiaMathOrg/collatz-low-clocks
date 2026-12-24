import Collatz.Community.Ledger.EPeakDcThresholdsExt168

/- [lean-e] dc sign thresholds m=1400..1407 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt168; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt175

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1400 : epeakE 3800 1400 < (1 + (8 / 3) * (2 / 3) ^ 1400) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3800) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3800) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3800 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1399) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1400) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1401) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1400) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1400 {s : ℕ} (hs : 3800 ≤ s) :
    epeakE s 1400 < (1 + (8 / 3) * (2 / 3) ^ 1400) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1400

theorem dc_neg_of_ge_m1400 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1400)) / 16 + G / (64 * 3 ^ 1400))
        + epeakE s 1400)
    (hs : 3800 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1400

theorem threshold_m1401 : epeakE 3803 1401 < (1 + (8 / 3) * (2 / 3) ^ 1401) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3803) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3803) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3803 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1400) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1401) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1402) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1401) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1401 {s : ℕ} (hs : 3803 ≤ s) :
    epeakE s 1401 < (1 + (8 / 3) * (2 / 3) ^ 1401) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1401

theorem dc_neg_of_ge_m1401 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1401)) / 16 + G / (64 * 3 ^ 1401))
        + epeakE s 1401)
    (hs : 3803 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1401

theorem threshold_m1402 : epeakE 3806 1402 < (1 + (8 / 3) * (2 / 3) ^ 1402) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3806) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3806) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3806 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1401) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1402) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1403) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1402) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1402 {s : ℕ} (hs : 3806 ≤ s) :
    epeakE s 1402 < (1 + (8 / 3) * (2 / 3) ^ 1402) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1402

theorem dc_neg_of_ge_m1402 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1402)) / 16 + G / (64 * 3 ^ 1402))
        + epeakE s 1402)
    (hs : 3806 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1402

theorem threshold_m1403 : epeakE 3808 1403 < (1 + (8 / 3) * (2 / 3) ^ 1403) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3808) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3808) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3808 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1402) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1403) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1404) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1403) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1403 {s : ℕ} (hs : 3808 ≤ s) :
    epeakE s 1403 < (1 + (8 / 3) * (2 / 3) ^ 1403) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1403

theorem dc_neg_of_ge_m1403 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1403)) / 16 + G / (64 * 3 ^ 1403))
        + epeakE s 1403)
    (hs : 3808 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1403

theorem threshold_m1404 : epeakE 3811 1404 < (1 + (8 / 3) * (2 / 3) ^ 1404) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3811) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3811) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3811 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1403) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1404) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1405) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1404) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1404 {s : ℕ} (hs : 3811 ≤ s) :
    epeakE s 1404 < (1 + (8 / 3) * (2 / 3) ^ 1404) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1404

theorem dc_neg_of_ge_m1404 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1404)) / 16 + G / (64 * 3 ^ 1404))
        + epeakE s 1404)
    (hs : 3811 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1404

theorem threshold_m1405 : epeakE 3814 1405 < (1 + (8 / 3) * (2 / 3) ^ 1405) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3814) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3814) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3814 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1404) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1405) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1406) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1405) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1405 {s : ℕ} (hs : 3814 ≤ s) :
    epeakE s 1405 < (1 + (8 / 3) * (2 / 3) ^ 1405) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1405

theorem dc_neg_of_ge_m1405 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1405)) / 16 + G / (64 * 3 ^ 1405))
        + epeakE s 1405)
    (hs : 3814 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1405

theorem threshold_m1406 : epeakE 3816 1406 < (1 + (8 / 3) * (2 / 3) ^ 1406) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3816) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3816) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3816 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1405) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1406) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1407) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1406) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1406 {s : ℕ} (hs : 3816 ≤ s) :
    epeakE s 1406 < (1 + (8 / 3) * (2 / 3) ^ 1406) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1406

theorem dc_neg_of_ge_m1406 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1406)) / 16 + G / (64 * 3 ^ 1406))
        + epeakE s 1406)
    (hs : 3816 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1406

theorem threshold_m1407 : epeakE 3819 1407 < (1 + (8 / 3) * (2 / 3) ^ 1407) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3819) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3819) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3819 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1406) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1407) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1408) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1407) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1407 {s : ℕ} (hs : 3819 ≤ s) :
    epeakE s 1407 < (1 + (8 / 3) * (2 / 3) ^ 1407) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1407

theorem dc_neg_of_ge_m1407 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1407)) / 16 + G / (64 * 3 ^ 1407))
        + epeakE s 1407)
    (hs : 3819 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1407

end CollatzConjecture.EPeakDcThresholdsExt175
