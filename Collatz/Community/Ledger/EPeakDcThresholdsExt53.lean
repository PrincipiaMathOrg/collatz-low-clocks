import Collatz.Community.Ledger.EPeakDcThresholdsExt52

/- [lean-e] dc sign thresholds m=424..431 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers; 128-chunk exponent-split
norm_num proof. B-B0/P bounds and fac/dc identification NOT
established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt53

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m424 : epeakE 1156 424 < (1 + (8 / 3) * (2 / 3) ^ 424) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1156) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1156) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 424) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 424) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1156 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (424 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (424 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m424 {s : ℕ} (hs : 1156 ≤ s) :
    epeakE s 424 < (1 + (8 / 3) * (2 / 3) ^ 424) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m424

theorem dc_neg_of_ge_m424 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 424)) / 16 + G / (64 * 3 ^ 424))
        + epeakE s 424)
    (hs : 1156 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m424

theorem threshold_m425 : epeakE 1158 425 < (1 + (8 / 3) * (2 / 3) ^ 425) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1158) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1158) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 425) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 425) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1158 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (425 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (425 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m425 {s : ℕ} (hs : 1158 ≤ s) :
    epeakE s 425 < (1 + (8 / 3) * (2 / 3) ^ 425) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m425

theorem dc_neg_of_ge_m425 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 425)) / 16 + G / (64 * 3 ^ 425))
        + epeakE s 425)
    (hs : 1158 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m425

theorem threshold_m426 : epeakE 1161 426 < (1 + (8 / 3) * (2 / 3) ^ 426) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1161) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1161) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 426) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 426) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1161 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (426 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (426 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m426 {s : ℕ} (hs : 1161 ≤ s) :
    epeakE s 426 < (1 + (8 / 3) * (2 / 3) ^ 426) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m426

theorem dc_neg_of_ge_m426 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 426)) / 16 + G / (64 * 3 ^ 426))
        + epeakE s 426)
    (hs : 1161 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m426

theorem threshold_m427 : epeakE 1164 427 < (1 + (8 / 3) * (2 / 3) ^ 427) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1164) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1164) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 427) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 427) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1164 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (427 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (427 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m427 {s : ℕ} (hs : 1164 ≤ s) :
    epeakE s 427 < (1 + (8 / 3) * (2 / 3) ^ 427) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m427

theorem dc_neg_of_ge_m427 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 427)) / 16 + G / (64 * 3 ^ 427))
        + epeakE s 427)
    (hs : 1164 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m427

theorem threshold_m428 : epeakE 1167 428 < (1 + (8 / 3) * (2 / 3) ^ 428) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1167) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1167) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 428) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 428) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1167 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (428 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (428 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m428 {s : ℕ} (hs : 1167 ≤ s) :
    epeakE s 428 < (1 + (8 / 3) * (2 / 3) ^ 428) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m428

theorem dc_neg_of_ge_m428 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 428)) / 16 + G / (64 * 3 ^ 428))
        + epeakE s 428)
    (hs : 1167 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m428

theorem threshold_m429 : epeakE 1169 429 < (1 + (8 / 3) * (2 / 3) ^ 429) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1169) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1169) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 429) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 429) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1169 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (429 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (429 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m429 {s : ℕ} (hs : 1169 ≤ s) :
    epeakE s 429 < (1 + (8 / 3) * (2 / 3) ^ 429) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m429

theorem dc_neg_of_ge_m429 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 429)) / 16 + G / (64 * 3 ^ 429))
        + epeakE s 429)
    (hs : 1169 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m429

theorem threshold_m430 : epeakE 1172 430 < (1 + (8 / 3) * (2 / 3) ^ 430) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1172) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1172) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 430) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 430) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1172 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (430 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (430 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m430 {s : ℕ} (hs : 1172 ≤ s) :
    epeakE s 430 < (1 + (8 / 3) * (2 / 3) ^ 430) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m430

theorem dc_neg_of_ge_m430 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 430)) / 16 + G / (64 * 3 ^ 430))
        + epeakE s 430)
    (hs : 1172 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m430

theorem threshold_m431 : epeakE 1175 431 < (1 + (8 / 3) * (2 / 3) ^ 431) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1175) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1175) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 431) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 431) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1175 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (431 - 1)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ (431 + 1)) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m431 {s : ℕ} (hs : 1175 ≤ s) :
    epeakE s 431 < (1 + (8 / 3) * (2 / 3) ^ 431) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m431

theorem dc_neg_of_ge_m431 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 431)) / 16 + G / (64 * 3 ^ 431))
        + epeakE s 431)
    (hs : 1175 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m431

end CollatzConjecture.EPeakDcThresholdsExt53
