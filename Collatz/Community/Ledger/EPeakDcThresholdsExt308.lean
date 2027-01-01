import Collatz.Community.Ledger.EPeakDcThresholdsExt291

/- [lean-e] dc sign thresholds m=2464..2471 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt308

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2464 : epeakE 6683 2464 < (1 + (8 / 3) * (2 / 3) ^ 2464) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6683) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6683) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6683 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2463) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2464) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2465) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2464) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2464 {s : ℕ} (hs : 6683 ≤ s) :
    epeakE s 2464 < (1 + (8 / 3) * (2 / 3) ^ 2464) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2464

theorem dc_neg_of_ge_m2464 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2464)) / 16 + G / (64 * 3 ^ 2464))
        + epeakE s 2464)
    (hs : 6683 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2464

theorem threshold_m2465 : epeakE 6686 2465 < (1 + (8 / 3) * (2 / 3) ^ 2465) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6686) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6686) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6686 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2464) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2465) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2466) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2465) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2465 {s : ℕ} (hs : 6686 ≤ s) :
    epeakE s 2465 < (1 + (8 / 3) * (2 / 3) ^ 2465) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2465

theorem dc_neg_of_ge_m2465 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2465)) / 16 + G / (64 * 3 ^ 2465))
        + epeakE s 2465)
    (hs : 6686 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2465

theorem threshold_m2466 : epeakE 6689 2466 < (1 + (8 / 3) * (2 / 3) ^ 2466) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6689) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6689) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6689 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2465) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2466) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2467) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2466) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2466 {s : ℕ} (hs : 6689 ≤ s) :
    epeakE s 2466 < (1 + (8 / 3) * (2 / 3) ^ 2466) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2466

theorem dc_neg_of_ge_m2466 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2466)) / 16 + G / (64 * 3 ^ 2466))
        + epeakE s 2466)
    (hs : 6689 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2466

theorem threshold_m2467 : epeakE 6691 2467 < (1 + (8 / 3) * (2 / 3) ^ 2467) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6691) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6691) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6691 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2466) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2467) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2468) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2467) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2467 {s : ℕ} (hs : 6691 ≤ s) :
    epeakE s 2467 < (1 + (8 / 3) * (2 / 3) ^ 2467) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2467

theorem dc_neg_of_ge_m2467 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2467)) / 16 + G / (64 * 3 ^ 2467))
        + epeakE s 2467)
    (hs : 6691 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2467

theorem threshold_m2468 : epeakE 6694 2468 < (1 + (8 / 3) * (2 / 3) ^ 2468) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6694) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6694) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6694 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2467) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2468) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2469) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2468) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2468 {s : ℕ} (hs : 6694 ≤ s) :
    epeakE s 2468 < (1 + (8 / 3) * (2 / 3) ^ 2468) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2468

theorem dc_neg_of_ge_m2468 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2468)) / 16 + G / (64 * 3 ^ 2468))
        + epeakE s 2468)
    (hs : 6694 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2468

theorem threshold_m2469 : epeakE 6697 2469 < (1 + (8 / 3) * (2 / 3) ^ 2469) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6697) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6697) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6697 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2468) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2469) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2470) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2469) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2469 {s : ℕ} (hs : 6697 ≤ s) :
    epeakE s 2469 < (1 + (8 / 3) * (2 / 3) ^ 2469) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2469

theorem dc_neg_of_ge_m2469 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2469)) / 16 + G / (64 * 3 ^ 2469))
        + epeakE s 2469)
    (hs : 6697 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2469

theorem threshold_m2470 : epeakE 6699 2470 < (1 + (8 / 3) * (2 / 3) ^ 2470) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6699) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6699) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6699 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2469) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2470) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2471) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2470) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2470 {s : ℕ} (hs : 6699 ≤ s) :
    epeakE s 2470 < (1 + (8 / 3) * (2 / 3) ^ 2470) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2470

theorem dc_neg_of_ge_m2470 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2470)) / 16 + G / (64 * 3 ^ 2470))
        + epeakE s 2470)
    (hs : 6699 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2470

theorem threshold_m2471 : epeakE 6702 2471 < (1 + (8 / 3) * (2 / 3) ^ 2471) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6702) = ((108 / 125 : ℝ) ^ 128) ^ 52 * (108 / 125 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6702) = ((2 / 3 : ℝ) ^ 128) ^ 52 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6702 + 2)) = ((2 : ℝ) ^ 128) ^ 52 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2470) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2471) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2472) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2471) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2471 {s : ℕ} (hs : 6702 ≤ s) :
    epeakE s 2471 < (1 + (8 / 3) * (2 / 3) ^ 2471) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2471

theorem dc_neg_of_ge_m2471 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2471)) / 16 + G / (64 * 3 ^ 2471))
        + epeakE s 2471)
    (hs : 6702 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2471

end CollatzConjecture.EPeakDcThresholdsExt308
