import Collatz.Community.Ledger.EPeakDcThresholdsExt285

-- [lean-e] dc sign thresholds m=2576..2583 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt285; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt322

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2576 : epeakE 6987 2576 < (1 + (8 / 3) * (2 / 3) ^ 2576) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6987) = (((108 / 125 : ℝ)) ^ 128) ^ 54 * ((108 / 125 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6987) = (((2 / 3 : ℝ)) ^ 128) ^ 54 * ((2 / 3 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6987 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2575) = (((2 : ℝ)) ^ 128) ^ 20 * ((2 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2576) = (((3 : ℝ)) ^ 128) ^ 20 * ((3 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2577) = (((3 : ℝ)) ^ 128) ^ 20 * ((3 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2576) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2576 {s : ℕ} (hs : 6987 ≤ s) :
    epeakE s 2576 < (1 + (8 / 3) * (2 / 3) ^ 2576) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2576

theorem dc_neg_of_ge_m2576 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2576)) / 16 + G / (64 * 3 ^ 2576))
        + epeakE s 2576)
    (hs : 6987 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2576


theorem threshold_m2577 : epeakE 6989 2577 < (1 + (8 / 3) * (2 / 3) ^ 2577) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6989) = (((108 / 125 : ℝ)) ^ 128) ^ 54 * ((108 / 125 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6989) = (((2 / 3 : ℝ)) ^ 128) ^ 54 * ((2 / 3 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6989 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2576) = (((2 : ℝ)) ^ 128) ^ 20 * ((2 : ℝ)) ^ 16 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2577) = (((3 : ℝ)) ^ 128) ^ 20 * ((3 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2578) = (((3 : ℝ)) ^ 128) ^ 20 * ((3 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2577) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2577 {s : ℕ} (hs : 6989 ≤ s) :
    epeakE s 2577 < (1 + (8 / 3) * (2 / 3) ^ 2577) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2577

theorem dc_neg_of_ge_m2577 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2577)) / 16 + G / (64 * 3 ^ 2577))
        + epeakE s 2577)
    (hs : 6989 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2577


theorem threshold_m2578 : epeakE 6992 2578 < (1 + (8 / 3) * (2 / 3) ^ 2578) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6992) = (((108 / 125 : ℝ)) ^ 128) ^ 54 * ((108 / 125 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6992) = (((2 / 3 : ℝ)) ^ 128) ^ 54 * ((2 / 3 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6992 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2577) = (((2 : ℝ)) ^ 128) ^ 20 * ((2 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2578) = (((3 : ℝ)) ^ 128) ^ 20 * ((3 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2579) = (((3 : ℝ)) ^ 128) ^ 20 * ((3 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2578) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2578 {s : ℕ} (hs : 6992 ≤ s) :
    epeakE s 2578 < (1 + (8 / 3) * (2 / 3) ^ 2578) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2578

theorem dc_neg_of_ge_m2578 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2578)) / 16 + G / (64 * 3 ^ 2578))
        + epeakE s 2578)
    (hs : 6992 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2578


theorem threshold_m2579 : epeakE 6995 2579 < (1 + (8 / 3) * (2 / 3) ^ 2579) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6995) = (((108 / 125 : ℝ)) ^ 128) ^ 54 * ((108 / 125 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6995) = (((2 / 3 : ℝ)) ^ 128) ^ 54 * ((2 / 3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6995 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2578) = (((2 : ℝ)) ^ 128) ^ 20 * ((2 : ℝ)) ^ 18 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2579) = (((3 : ℝ)) ^ 128) ^ 20 * ((3 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2580) = (((3 : ℝ)) ^ 128) ^ 20 * ((3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2579) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2579 {s : ℕ} (hs : 6995 ≤ s) :
    epeakE s 2579 < (1 + (8 / 3) * (2 / 3) ^ 2579) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2579

theorem dc_neg_of_ge_m2579 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2579)) / 16 + G / (64 * 3 ^ 2579))
        + epeakE s 2579)
    (hs : 6995 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2579


theorem threshold_m2580 : epeakE 6997 2580 < (1 + (8 / 3) * (2 / 3) ^ 2580) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6997) = (((108 / 125 : ℝ)) ^ 128) ^ 54 * ((108 / 125 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6997) = (((2 / 3 : ℝ)) ^ 128) ^ 54 * ((2 / 3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6997 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2579) = (((2 : ℝ)) ^ 128) ^ 20 * ((2 : ℝ)) ^ 19 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2580) = (((3 : ℝ)) ^ 128) ^ 20 * ((3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2581) = (((3 : ℝ)) ^ 128) ^ 20 * ((3 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2580) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2580 {s : ℕ} (hs : 6997 ≤ s) :
    epeakE s 2580 < (1 + (8 / 3) * (2 / 3) ^ 2580) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2580

theorem dc_neg_of_ge_m2580 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2580)) / 16 + G / (64 * 3 ^ 2580))
        + epeakE s 2580)
    (hs : 6997 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2580


theorem threshold_m2581 : epeakE 7000 2581 < (1 + (8 / 3) * (2 / 3) ^ 2581) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 7000) = (((108 / 125 : ℝ)) ^ 128) ^ 54 * ((108 / 125 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 7000) = (((2 / 3 : ℝ)) ^ 128) ^ 54 * ((2 / 3 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (7000 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2580) = (((2 : ℝ)) ^ 128) ^ 20 * ((2 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2581) = (((3 : ℝ)) ^ 128) ^ 20 * ((3 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2582) = (((3 : ℝ)) ^ 128) ^ 20 * ((3 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2581) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2581 {s : ℕ} (hs : 7000 ≤ s) :
    epeakE s 2581 < (1 + (8 / 3) * (2 / 3) ^ 2581) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2581

theorem dc_neg_of_ge_m2581 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2581)) / 16 + G / (64 * 3 ^ 2581))
        + epeakE s 2581)
    (hs : 7000 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2581


theorem threshold_m2582 : epeakE 7003 2582 < (1 + (8 / 3) * (2 / 3) ^ 2582) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 7003) = (((108 / 125 : ℝ)) ^ 128) ^ 54 * ((108 / 125 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 7003) = (((2 / 3 : ℝ)) ^ 128) ^ 54 * ((2 / 3 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (7003 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2581) = (((2 : ℝ)) ^ 128) ^ 20 * ((2 : ℝ)) ^ 21 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2582) = (((3 : ℝ)) ^ 128) ^ 20 * ((3 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2583) = (((3 : ℝ)) ^ 128) ^ 20 * ((3 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2582) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2582 {s : ℕ} (hs : 7003 ≤ s) :
    epeakE s 2582 < (1 + (8 / 3) * (2 / 3) ^ 2582) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2582

theorem dc_neg_of_ge_m2582 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2582)) / 16 + G / (64 * 3 ^ 2582))
        + epeakE s 2582)
    (hs : 7003 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2582


theorem threshold_m2583 : epeakE 7006 2583 < (1 + (8 / 3) * (2 / 3) ^ 2583) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 7006) = (((108 / 125 : ℝ)) ^ 128) ^ 54 * ((108 / 125 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 7006) = (((2 / 3 : ℝ)) ^ 128) ^ 54 * ((2 / 3 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (7006 + 2)) = ((2 : ℝ) ^ 128) ^ 54 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2582) = (((2 : ℝ)) ^ 128) ^ 20 * ((2 : ℝ)) ^ 22 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2583) = (((3 : ℝ)) ^ 128) ^ 20 * ((3 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2584) = (((3 : ℝ)) ^ 128) ^ 20 * ((3 : ℝ)) ^ 24 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2583) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2583 {s : ℕ} (hs : 7006 ≤ s) :
    epeakE s 2583 < (1 + (8 / 3) * (2 / 3) ^ 2583) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2583

theorem dc_neg_of_ge_m2583 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2583)) / 16 + G / (64 * 3 ^ 2583))
        + epeakE s 2583)
    (hs : 7006 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2583


end CollatzConjecture.EPeakDcThresholdsExt322
