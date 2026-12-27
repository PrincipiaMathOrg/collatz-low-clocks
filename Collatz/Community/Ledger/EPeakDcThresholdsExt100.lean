import Collatz.Community.Ledger.EPeakDcThresholdsExt97

/- [lean-e] dc sign thresholds m=800..807 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt97; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt100

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m800 : epeakE 2174 800 < (1 + (8 / 3) * (2 / 3) ^ 800) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2174) = ((108 / 125 : ℝ) ^ 128) ^ 16 * (108 / 125 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2174) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2174 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 799) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 800) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 801) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 800) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m800 {s : ℕ} (hs : 2174 ≤ s) :
    epeakE s 800 < (1 + (8 / 3) * (2 / 3) ^ 800) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m800

theorem dc_neg_of_ge_m800 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 800)) / 16 + G / (64 * 3 ^ 800))
        + epeakE s 800)
    (hs : 2174 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m800

theorem threshold_m801 : epeakE 2177 801 < (1 + (8 / 3) * (2 / 3) ^ 801) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2177) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2177) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2177 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 800) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 801) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 802) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 801) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m801 {s : ℕ} (hs : 2177 ≤ s) :
    epeakE s 801 < (1 + (8 / 3) * (2 / 3) ^ 801) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m801

theorem dc_neg_of_ge_m801 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 801)) / 16 + G / (64 * 3 ^ 801))
        + epeakE s 801)
    (hs : 2177 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m801

theorem threshold_m802 : epeakE 2180 802 < (1 + (8 / 3) * (2 / 3) ^ 802) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2180) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2180) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2180 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 801) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 802) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 803) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 802) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m802 {s : ℕ} (hs : 2180 ≤ s) :
    epeakE s 802 < (1 + (8 / 3) * (2 / 3) ^ 802) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m802

theorem dc_neg_of_ge_m802 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 802)) / 16 + G / (64 * 3 ^ 802))
        + epeakE s 802)
    (hs : 2180 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m802

theorem threshold_m803 : epeakE 2183 803 < (1 + (8 / 3) * (2 / 3) ^ 803) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2183) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2183) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2183 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 802) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 803) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 804) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 803) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m803 {s : ℕ} (hs : 2183 ≤ s) :
    epeakE s 803 < (1 + (8 / 3) * (2 / 3) ^ 803) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m803

theorem dc_neg_of_ge_m803 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 803)) / 16 + G / (64 * 3 ^ 803))
        + epeakE s 803)
    (hs : 2183 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m803

theorem threshold_m804 : epeakE 2185 804 < (1 + (8 / 3) * (2 / 3) ^ 804) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2185) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2185) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2185 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 803) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 804) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 805) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 804) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m804 {s : ℕ} (hs : 2185 ≤ s) :
    epeakE s 804 < (1 + (8 / 3) * (2 / 3) ^ 804) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m804

theorem dc_neg_of_ge_m804 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 804)) / 16 + G / (64 * 3 ^ 804))
        + epeakE s 804)
    (hs : 2185 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m804

theorem threshold_m805 : epeakE 2188 805 < (1 + (8 / 3) * (2 / 3) ^ 805) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2188) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2188) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2188 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 804) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 805) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 806) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 805) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m805 {s : ℕ} (hs : 2188 ≤ s) :
    epeakE s 805 < (1 + (8 / 3) * (2 / 3) ^ 805) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m805

theorem dc_neg_of_ge_m805 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 805)) / 16 + G / (64 * 3 ^ 805))
        + epeakE s 805)
    (hs : 2188 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m805

theorem threshold_m806 : epeakE 2191 806 < (1 + (8 / 3) * (2 / 3) ^ 806) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2191) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2191) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2191 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 805) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 806) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 807) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 806) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m806 {s : ℕ} (hs : 2191 ≤ s) :
    epeakE s 806 < (1 + (8 / 3) * (2 / 3) ^ 806) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m806

theorem dc_neg_of_ge_m806 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 806)) / 16 + G / (64 * 3 ^ 806))
        + epeakE s 806)
    (hs : 2191 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m806

theorem threshold_m807 : epeakE 2193 807 < (1 + (8 / 3) * (2 / 3) ^ 807) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2193) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2193) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2193 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 806) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 807) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 808) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 807) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m807 {s : ℕ} (hs : 2193 ≤ s) :
    epeakE s 807 < (1 + (8 / 3) * (2 / 3) ^ 807) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m807

theorem dc_neg_of_ge_m807 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 807)) / 16 + G / (64 * 3 ^ 807))
        + epeakE s 807)
    (hs : 2193 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m807

end CollatzConjecture.EPeakDcThresholdsExt100
