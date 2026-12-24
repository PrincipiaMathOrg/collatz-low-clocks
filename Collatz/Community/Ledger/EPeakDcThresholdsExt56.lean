import Collatz.Community.Ledger.EPeakDcThresholdsExt55

/- [lean-e] dc sign thresholds m=448..455 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers; 128-chunk exponent-split
norm_num proof. B-B0/P bounds and fac/dc identification NOT
established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt56

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m448 : epeakE 1221 448 < (1 + (8 / 3) * (2 / 3) ^ 448) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1221) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1221) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 448) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 448) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1221 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (448 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (448 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m448 {s : ℕ} (hs : 1221 ≤ s) :
    epeakE s 448 < (1 + (8 / 3) * (2 / 3) ^ 448) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m448

theorem dc_neg_of_ge_m448 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 448)) / 16 + G / (64 * 3 ^ 448))
        + epeakE s 448)
    (hs : 1221 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m448

theorem threshold_m449 : epeakE 1223 449 < (1 + (8 / 3) * (2 / 3) ^ 449) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1223) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1223) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 449) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 449) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1223 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (449 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (449 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m449 {s : ℕ} (hs : 1223 ≤ s) :
    epeakE s 449 < (1 + (8 / 3) * (2 / 3) ^ 449) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m449

theorem dc_neg_of_ge_m449 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 449)) / 16 + G / (64 * 3 ^ 449))
        + epeakE s 449)
    (hs : 1223 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m449

theorem threshold_m450 : epeakE 1226 450 < (1 + (8 / 3) * (2 / 3) ^ 450) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1226) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1226) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 450) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 450) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1226 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (450 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (450 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m450 {s : ℕ} (hs : 1226 ≤ s) :
    epeakE s 450 < (1 + (8 / 3) * (2 / 3) ^ 450) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m450

theorem dc_neg_of_ge_m450 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 450)) / 16 + G / (64 * 3 ^ 450))
        + epeakE s 450)
    (hs : 1226 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m450

theorem threshold_m451 : epeakE 1229 451 < (1 + (8 / 3) * (2 / 3) ^ 451) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1229) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1229) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 451) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 451) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1229 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (451 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (451 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m451 {s : ℕ} (hs : 1229 ≤ s) :
    epeakE s 451 < (1 + (8 / 3) * (2 / 3) ^ 451) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m451

theorem dc_neg_of_ge_m451 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 451)) / 16 + G / (64 * 3 ^ 451))
        + epeakE s 451)
    (hs : 1229 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m451

theorem threshold_m452 : epeakE 1232 452 < (1 + (8 / 3) * (2 / 3) ^ 452) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1232) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1232) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 452) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 452) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1232 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (452 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (452 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m452 {s : ℕ} (hs : 1232 ≤ s) :
    epeakE s 452 < (1 + (8 / 3) * (2 / 3) ^ 452) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m452

theorem dc_neg_of_ge_m452 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 452)) / 16 + G / (64 * 3 ^ 452))
        + epeakE s 452)
    (hs : 1232 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m452

theorem threshold_m453 : epeakE 1234 453 < (1 + (8 / 3) * (2 / 3) ^ 453) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1234) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1234) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 453) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 453) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1234 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (453 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (453 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m453 {s : ℕ} (hs : 1234 ≤ s) :
    epeakE s 453 < (1 + (8 / 3) * (2 / 3) ^ 453) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m453

theorem dc_neg_of_ge_m453 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 453)) / 16 + G / (64 * 3 ^ 453))
        + epeakE s 453)
    (hs : 1234 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m453

theorem threshold_m454 : epeakE 1237 454 < (1 + (8 / 3) * (2 / 3) ^ 454) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1237) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1237) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 454) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 454) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1237 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (454 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (454 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m454 {s : ℕ} (hs : 1237 ≤ s) :
    epeakE s 454 < (1 + (8 / 3) * (2 / 3) ^ 454) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m454

theorem dc_neg_of_ge_m454 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 454)) / 16 + G / (64 * 3 ^ 454))
        + epeakE s 454)
    (hs : 1237 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m454

theorem threshold_m455 : epeakE 1240 455 < (1 + (8 / 3) * (2 / 3) ^ 455) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1240) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1240) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 455) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 455) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1240 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (455 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (455 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m455 {s : ℕ} (hs : 1240 ≤ s) :
    epeakE s 455 < (1 + (8 / 3) * (2 / 3) ^ 455) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m455

theorem dc_neg_of_ge_m455 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 455)) / 16 + G / (64 * 3 ^ 455))
        + epeakE s 455)
    (hs : 1240 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m455

end CollatzConjecture.EPeakDcThresholdsExt56
