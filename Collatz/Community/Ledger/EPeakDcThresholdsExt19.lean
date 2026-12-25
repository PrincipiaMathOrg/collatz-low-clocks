import Collatz.Community.Ledger.EPeakDcThresholdsExt18

/- [lean-e] dc sign thresholds m=152..159 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt19

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m152 : epeakE 419 152 < (1 + (8 / 3) * (2 / 3) ^ 152) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 419) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 419) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (419 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m152 {s : ℕ} (hs : 419 ≤ s) :
    epeakE s 152 < (1 + (8 / 3) * (2 / 3) ^ 152) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m152

theorem dc_neg_of_ge_m152 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 152)) / 16 + G / (64 * 3 ^ 152))
        + epeakE s 152)
    (hs : 419 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m152

theorem threshold_m153 : epeakE 421 153 < (1 + (8 / 3) * (2 / 3) ^ 153) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 421) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 421) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (421 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m153 {s : ℕ} (hs : 421 ≤ s) :
    epeakE s 153 < (1 + (8 / 3) * (2 / 3) ^ 153) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m153

theorem dc_neg_of_ge_m153 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 153)) / 16 + G / (64 * 3 ^ 153))
        + epeakE s 153)
    (hs : 421 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m153

theorem threshold_m154 : epeakE 424 154 < (1 + (8 / 3) * (2 / 3) ^ 154) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 424) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 424) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (424 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m154 {s : ℕ} (hs : 424 ≤ s) :
    epeakE s 154 < (1 + (8 / 3) * (2 / 3) ^ 154) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m154

theorem dc_neg_of_ge_m154 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 154)) / 16 + G / (64 * 3 ^ 154))
        + epeakE s 154)
    (hs : 424 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m154

theorem threshold_m155 : epeakE 427 155 < (1 + (8 / 3) * (2 / 3) ^ 155) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 427) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 427) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (427 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m155 {s : ℕ} (hs : 427 ≤ s) :
    epeakE s 155 < (1 + (8 / 3) * (2 / 3) ^ 155) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m155

theorem dc_neg_of_ge_m155 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 155)) / 16 + G / (64 * 3 ^ 155))
        + epeakE s 155)
    (hs : 427 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m155

theorem threshold_m156 : epeakE 430 156 < (1 + (8 / 3) * (2 / 3) ^ 156) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 430) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 430) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (430 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m156 {s : ℕ} (hs : 430 ≤ s) :
    epeakE s 156 < (1 + (8 / 3) * (2 / 3) ^ 156) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m156

theorem dc_neg_of_ge_m156 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 156)) / 16 + G / (64 * 3 ^ 156))
        + epeakE s 156)
    (hs : 430 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m156

theorem threshold_m157 : epeakE 432 157 < (1 + (8 / 3) * (2 / 3) ^ 157) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 432) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 432) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (432 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m157 {s : ℕ} (hs : 432 ≤ s) :
    epeakE s 157 < (1 + (8 / 3) * (2 / 3) ^ 157) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m157

theorem dc_neg_of_ge_m157 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 157)) / 16 + G / (64 * 3 ^ 157))
        + epeakE s 157)
    (hs : 432 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m157

theorem threshold_m158 : epeakE 435 158 < (1 + (8 / 3) * (2 / 3) ^ 158) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 435) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 435) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (435 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m158 {s : ℕ} (hs : 435 ≤ s) :
    epeakE s 158 < (1 + (8 / 3) * (2 / 3) ^ 158) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m158

theorem dc_neg_of_ge_m158 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 158)) / 16 + G / (64 * 3 ^ 158))
        + epeakE s 158)
    (hs : 435 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m158

theorem threshold_m159 : epeakE 438 159 < (1 + (8 / 3) * (2 / 3) ^ 159) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 438) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 438) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (438 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m159 {s : ℕ} (hs : 438 ≤ s) :
    epeakE s 159 < (1 + (8 / 3) * (2 / 3) ^ 159) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m159

theorem dc_neg_of_ge_m159 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 159)) / 16 + G / (64 * 3 ^ 159))
        + epeakE s 159)
    (hs : 438 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m159

end CollatzConjecture.EPeakDcThresholdsExt19
