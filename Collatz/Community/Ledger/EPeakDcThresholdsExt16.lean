import Collatz.Community.Ledger.EPeakDcThresholdsExt14

/- [lean-e] dc sign thresholds m=128..135 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports Ext14 (Ext15 m=120..127
held separately, not yet landed). B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt16

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m128 : epeakE 354 128 < (1 + (8 / 3) * (2 / 3) ^ 128) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 354) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 354) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (354 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m128 {s : ℕ} (hs : 354 ≤ s) :
    epeakE s 128 < (1 + (8 / 3) * (2 / 3) ^ 128) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m128

theorem dc_neg_of_ge_m128 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 128)) / 16 + G / (64 * 3 ^ 128))
        + epeakE s 128)
    (hs : 354 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m128

theorem threshold_m129 : epeakE 356 129 < (1 + (8 / 3) * (2 / 3) ^ 129) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 356) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 356) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (356 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m129 {s : ℕ} (hs : 356 ≤ s) :
    epeakE s 129 < (1 + (8 / 3) * (2 / 3) ^ 129) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m129

theorem dc_neg_of_ge_m129 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 129)) / 16 + G / (64 * 3 ^ 129))
        + epeakE s 129)
    (hs : 356 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m129

theorem threshold_m130 : epeakE 359 130 < (1 + (8 / 3) * (2 / 3) ^ 130) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 359) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 359) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (359 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m130 {s : ℕ} (hs : 359 ≤ s) :
    epeakE s 130 < (1 + (8 / 3) * (2 / 3) ^ 130) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m130

theorem dc_neg_of_ge_m130 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 130)) / 16 + G / (64 * 3 ^ 130))
        + epeakE s 130)
    (hs : 359 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m130

theorem threshold_m131 : epeakE 362 131 < (1 + (8 / 3) * (2 / 3) ^ 131) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 362) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 362) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (362 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m131 {s : ℕ} (hs : 362 ≤ s) :
    epeakE s 131 < (1 + (8 / 3) * (2 / 3) ^ 131) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m131

theorem dc_neg_of_ge_m131 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 131)) / 16 + G / (64 * 3 ^ 131))
        + epeakE s 131)
    (hs : 362 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m131

theorem threshold_m132 : epeakE 365 132 < (1 + (8 / 3) * (2 / 3) ^ 132) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 365) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 365) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (365 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m132 {s : ℕ} (hs : 365 ≤ s) :
    epeakE s 132 < (1 + (8 / 3) * (2 / 3) ^ 132) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m132

theorem dc_neg_of_ge_m132 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 132)) / 16 + G / (64 * 3 ^ 132))
        + epeakE s 132)
    (hs : 365 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m132

theorem threshold_m133 : epeakE 367 133 < (1 + (8 / 3) * (2 / 3) ^ 133) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 367) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 367) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (367 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m133 {s : ℕ} (hs : 367 ≤ s) :
    epeakE s 133 < (1 + (8 / 3) * (2 / 3) ^ 133) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m133

theorem dc_neg_of_ge_m133 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 133)) / 16 + G / (64 * 3 ^ 133))
        + epeakE s 133)
    (hs : 367 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m133

theorem threshold_m134 : epeakE 370 134 < (1 + (8 / 3) * (2 / 3) ^ 134) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 370) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 370) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (370 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m134 {s : ℕ} (hs : 370 ≤ s) :
    epeakE s 134 < (1 + (8 / 3) * (2 / 3) ^ 134) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m134

theorem dc_neg_of_ge_m134 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 134)) / 16 + G / (64 * 3 ^ 134))
        + epeakE s 134)
    (hs : 370 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m134

theorem threshold_m135 : epeakE 373 135 < (1 + (8 / 3) * (2 / 3) ^ 135) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 373) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 373) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (373 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m135 {s : ℕ} (hs : 373 ≤ s) :
    epeakE s 135 < (1 + (8 / 3) * (2 / 3) ^ 135) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m135

theorem dc_neg_of_ge_m135 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 135)) / 16 + G / (64 * 3 ^ 135))
        + epeakE s 135)
    (hs : 373 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m135

end CollatzConjecture.EPeakDcThresholdsExt16
