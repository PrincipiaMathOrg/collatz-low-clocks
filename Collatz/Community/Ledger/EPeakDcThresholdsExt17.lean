import Collatz.Community.Ledger.EPeakDcThresholdsExt16

/- [lean-e] dc sign thresholds m=136..143 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt17

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m136 : epeakE 375 136 < (1 + (8 / 3) * (2 / 3) ^ 136) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 375) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 375) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (375 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m136 {s : ℕ} (hs : 375 ≤ s) :
    epeakE s 136 < (1 + (8 / 3) * (2 / 3) ^ 136) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m136

theorem dc_neg_of_ge_m136 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 136)) / 16 + G / (64 * 3 ^ 136))
        + epeakE s 136)
    (hs : 375 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m136

theorem threshold_m137 : epeakE 378 137 < (1 + (8 / 3) * (2 / 3) ^ 137) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 378) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 378) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (378 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m137 {s : ℕ} (hs : 378 ≤ s) :
    epeakE s 137 < (1 + (8 / 3) * (2 / 3) ^ 137) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m137

theorem dc_neg_of_ge_m137 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 137)) / 16 + G / (64 * 3 ^ 137))
        + epeakE s 137)
    (hs : 378 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m137

theorem threshold_m138 : epeakE 381 138 < (1 + (8 / 3) * (2 / 3) ^ 138) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 381) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 381) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (381 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m138 {s : ℕ} (hs : 381 ≤ s) :
    epeakE s 138 < (1 + (8 / 3) * (2 / 3) ^ 138) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m138

theorem dc_neg_of_ge_m138 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 138)) / 16 + G / (64 * 3 ^ 138))
        + epeakE s 138)
    (hs : 381 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m138

theorem threshold_m139 : epeakE 384 139 < (1 + (8 / 3) * (2 / 3) ^ 139) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 384) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 128 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 384) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 128 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (384 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 128 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m139 {s : ℕ} (hs : 384 ≤ s) :
    epeakE s 139 < (1 + (8 / 3) * (2 / 3) ^ 139) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m139

theorem dc_neg_of_ge_m139 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 139)) / 16 + G / (64 * 3 ^ 139))
        + epeakE s 139)
    (hs : 384 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m139

theorem threshold_m140 : epeakE 386 140 < (1 + (8 / 3) * (2 / 3) ^ 140) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 386) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 130 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 386) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 130 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (386 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 130 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m140 {s : ℕ} (hs : 386 ≤ s) :
    epeakE s 140 < (1 + (8 / 3) * (2 / 3) ^ 140) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m140

theorem dc_neg_of_ge_m140 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 140)) / 16 + G / (64 * 3 ^ 140))
        + epeakE s 140)
    (hs : 386 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m140

theorem threshold_m141 : epeakE 389 141 < (1 + (8 / 3) * (2 / 3) ^ 141) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 389) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 133 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 389) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 133 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (389 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 133 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m141 {s : ℕ} (hs : 389 ≤ s) :
    epeakE s 141 < (1 + (8 / 3) * (2 / 3) ^ 141) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m141

theorem dc_neg_of_ge_m141 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 141)) / 16 + G / (64 * 3 ^ 141))
        + epeakE s 141)
    (hs : 389 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m141

theorem threshold_m142 : epeakE 392 142 < (1 + (8 / 3) * (2 / 3) ^ 142) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 392) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 136 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 392) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 136 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (392 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 136 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m142 {s : ℕ} (hs : 392 ≤ s) :
    epeakE s 142 < (1 + (8 / 3) * (2 / 3) ^ 142) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m142

theorem dc_neg_of_ge_m142 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 142)) / 16 + G / (64 * 3 ^ 142))
        + epeakE s 142)
    (hs : 392 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m142

theorem threshold_m143 : epeakE 394 143 < (1 + (8 / 3) * (2 / 3) ^ 143) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 394) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 138 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 394) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 138 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (394 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 138 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m143 {s : ℕ} (hs : 394 ≤ s) :
    epeakE s 143 < (1 + (8 / 3) * (2 / 3) ^ 143) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m143

theorem dc_neg_of_ge_m143 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 143)) / 16 + G / (64 * 3 ^ 143))
        + epeakE s 143)
    (hs : 394 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m143

end CollatzConjecture.EPeakDcThresholdsExt17
