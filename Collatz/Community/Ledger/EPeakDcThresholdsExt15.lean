import Collatz.Community.Ledger.EPeakDcThresholdsExt14

/- [lean-e] dc sign thresholds m=120..127 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt15

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m120 : epeakE 332 120 < (1 + (8 / 3) * (2 / 3) ^ 120) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 332) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 332) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (332 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m120 {s : ℕ} (hs : 332 ≤ s) :
    epeakE s 120 < (1 + (8 / 3) * (2 / 3) ^ 120) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m120

theorem dc_neg_of_ge_m120 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 120)) / 16 + G / (64 * 3 ^ 120))
        + epeakE s 120)
    (hs : 332 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m120

theorem threshold_m121 : epeakE 335 121 < (1 + (8 / 3) * (2 / 3) ^ 121) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 335) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 335) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (335 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m121 {s : ℕ} (hs : 335 ≤ s) :
    epeakE s 121 < (1 + (8 / 3) * (2 / 3) ^ 121) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m121

theorem dc_neg_of_ge_m121 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 121)) / 16 + G / (64 * 3 ^ 121))
        + epeakE s 121)
    (hs : 335 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m121

theorem threshold_m122 : epeakE 337 122 < (1 + (8 / 3) * (2 / 3) ^ 122) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 337) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 337) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (337 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m122 {s : ℕ} (hs : 337 ≤ s) :
    epeakE s 122 < (1 + (8 / 3) * (2 / 3) ^ 122) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m122

theorem dc_neg_of_ge_m122 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 122)) / 16 + G / (64 * 3 ^ 122))
        + epeakE s 122)
    (hs : 337 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m122

theorem threshold_m123 : epeakE 340 123 < (1 + (8 / 3) * (2 / 3) ^ 123) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 340) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 340) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (340 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m123 {s : ℕ} (hs : 340 ≤ s) :
    epeakE s 123 < (1 + (8 / 3) * (2 / 3) ^ 123) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m123

theorem dc_neg_of_ge_m123 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 123)) / 16 + G / (64 * 3 ^ 123))
        + epeakE s 123)
    (hs : 340 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m123

theorem threshold_m124 : epeakE 343 124 < (1 + (8 / 3) * (2 / 3) ^ 124) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 343) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 343) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (343 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m124 {s : ℕ} (hs : 343 ≤ s) :
    epeakE s 124 < (1 + (8 / 3) * (2 / 3) ^ 124) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m124

theorem dc_neg_of_ge_m124 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 124)) / 16 + G / (64 * 3 ^ 124))
        + epeakE s 124)
    (hs : 343 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m124

theorem threshold_m125 : epeakE 346 125 < (1 + (8 / 3) * (2 / 3) ^ 125) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 346) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 346) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (346 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m125 {s : ℕ} (hs : 346 ≤ s) :
    epeakE s 125 < (1 + (8 / 3) * (2 / 3) ^ 125) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m125

theorem dc_neg_of_ge_m125 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 125)) / 16 + G / (64 * 3 ^ 125))
        + epeakE s 125)
    (hs : 346 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m125

theorem threshold_m126 : epeakE 348 126 < (1 + (8 / 3) * (2 / 3) ^ 126) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 348) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 348) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (348 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m126 {s : ℕ} (hs : 348 ≤ s) :
    epeakE s 126 < (1 + (8 / 3) * (2 / 3) ^ 126) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m126

theorem dc_neg_of_ge_m126 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 126)) / 16 + G / (64 * 3 ^ 126))
        + epeakE s 126)
    (hs : 348 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m126

theorem threshold_m127 : epeakE 351 127 < (1 + (8 / 3) * (2 / 3) ^ 127) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 351) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 351) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (351 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m127 {s : ℕ} (hs : 351 ≤ s) :
    epeakE s 127 < (1 + (8 / 3) * (2 / 3) ^ 127) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m127

theorem dc_neg_of_ge_m127 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 127)) / 16 + G / (64 * 3 ^ 127))
        + epeakE s 127)
    (hs : 351 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m127

end CollatzConjecture.EPeakDcThresholdsExt15
