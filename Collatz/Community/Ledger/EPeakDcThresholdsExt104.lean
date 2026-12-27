import Collatz.Community.Ledger.EPeakDcThresholdsExt102

/- [lean-e] dc sign thresholds m=832..839 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext103 held by tcejvan19 unlanded at claim time, imports landed Ext102 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt104

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m832 : epeakE 2261 832 < (1 + (8 / 3) * (2 / 3) ^ 832) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2261) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2261) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2261 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 831) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 832) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 833) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 832) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m832 {s : ℕ} (hs : 2261 ≤ s) :
    epeakE s 832 < (1 + (8 / 3) * (2 / 3) ^ 832) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m832

theorem dc_neg_of_ge_m832 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 832)) / 16 + G / (64 * 3 ^ 832))
        + epeakE s 832)
    (hs : 2261 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m832

theorem threshold_m833 : epeakE 2264 833 < (1 + (8 / 3) * (2 / 3) ^ 833) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2264) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2264) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2264 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 832) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 833) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 834) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 833) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m833 {s : ℕ} (hs : 2264 ≤ s) :
    epeakE s 833 < (1 + (8 / 3) * (2 / 3) ^ 833) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m833

theorem dc_neg_of_ge_m833 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 833)) / 16 + G / (64 * 3 ^ 833))
        + epeakE s 833)
    (hs : 2264 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m833

theorem threshold_m834 : epeakE 2267 834 < (1 + (8 / 3) * (2 / 3) ^ 834) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2267) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2267) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2267 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 833) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 834) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 835) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 834) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m834 {s : ℕ} (hs : 2267 ≤ s) :
    epeakE s 834 < (1 + (8 / 3) * (2 / 3) ^ 834) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m834

theorem dc_neg_of_ge_m834 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 834)) / 16 + G / (64 * 3 ^ 834))
        + epeakE s 834)
    (hs : 2267 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m834

theorem threshold_m835 : epeakE 2269 835 < (1 + (8 / 3) * (2 / 3) ^ 835) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2269) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2269) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2269 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 834) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 835) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 836) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 835) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m835 {s : ℕ} (hs : 2269 ≤ s) :
    epeakE s 835 < (1 + (8 / 3) * (2 / 3) ^ 835) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m835

theorem dc_neg_of_ge_m835 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 835)) / 16 + G / (64 * 3 ^ 835))
        + epeakE s 835)
    (hs : 2269 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m835

theorem threshold_m836 : epeakE 2272 836 < (1 + (8 / 3) * (2 / 3) ^ 836) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2272) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2272) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2272 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 835) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 836) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 837) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 836) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m836 {s : ℕ} (hs : 2272 ≤ s) :
    epeakE s 836 < (1 + (8 / 3) * (2 / 3) ^ 836) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m836

theorem dc_neg_of_ge_m836 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 836)) / 16 + G / (64 * 3 ^ 836))
        + epeakE s 836)
    (hs : 2272 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m836

theorem threshold_m837 : epeakE 2275 837 < (1 + (8 / 3) * (2 / 3) ^ 837) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2275) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2275) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2275 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 836) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 837) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 838) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 837) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m837 {s : ℕ} (hs : 2275 ≤ s) :
    epeakE s 837 < (1 + (8 / 3) * (2 / 3) ^ 837) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m837

theorem dc_neg_of_ge_m837 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 837)) / 16 + G / (64 * 3 ^ 837))
        + epeakE s 837)
    (hs : 2275 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m837

theorem threshold_m838 : epeakE 2277 838 < (1 + (8 / 3) * (2 / 3) ^ 838) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2277) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2277) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2277 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 837) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 838) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 839) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 838) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m838 {s : ℕ} (hs : 2277 ≤ s) :
    epeakE s 838 < (1 + (8 / 3) * (2 / 3) ^ 838) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m838

theorem dc_neg_of_ge_m838 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 838)) / 16 + G / (64 * 3 ^ 838))
        + epeakE s 838)
    (hs : 2277 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m838

theorem threshold_m839 : epeakE 2280 839 < (1 + (8 / 3) * (2 / 3) ^ 839) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2280) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2280) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2280 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 838) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 839) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 840) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 839) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m839 {s : ℕ} (hs : 2280 ≤ s) :
    epeakE s 839 < (1 + (8 / 3) * (2 / 3) ^ 839) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m839

theorem dc_neg_of_ge_m839 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 839)) / 16 + G / (64 * 3 ^ 839))
        + epeakE s 839)
    (hs : 2280 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m839

end CollatzConjecture.EPeakDcThresholdsExt104
