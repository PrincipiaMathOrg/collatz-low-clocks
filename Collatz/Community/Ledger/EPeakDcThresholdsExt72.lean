import Collatz.Community.Ledger.EPeakDcThresholdsExt70

/- [lean-e] dc sign thresholds m=576..583 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt70; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt72

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m576 : epeakE 1568 576 < (1 + (8 / 3) * (2 / 3) ^ 576) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1568) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1568) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1568 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 575) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 576) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 577) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 576) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m576 {s : ℕ} (hs : 1568 ≤ s) :
    epeakE s 576 < (1 + (8 / 3) * (2 / 3) ^ 576) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m576

theorem dc_neg_of_ge_m576 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 576)) / 16 + G / (64 * 3 ^ 576))
        + epeakE s 576)
    (hs : 1568 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m576

theorem threshold_m577 : epeakE 1570 577 < (1 + (8 / 3) * (2 / 3) ^ 577) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1570) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1570) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1570 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 576) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 577) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 578) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 577) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m577 {s : ℕ} (hs : 1570 ≤ s) :
    epeakE s 577 < (1 + (8 / 3) * (2 / 3) ^ 577) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m577

theorem dc_neg_of_ge_m577 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 577)) / 16 + G / (64 * 3 ^ 577))
        + epeakE s 577)
    (hs : 1570 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m577

theorem threshold_m578 : epeakE 1573 578 < (1 + (8 / 3) * (2 / 3) ^ 578) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1573) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1573) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1573 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 577) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 578) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 579) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 578) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m578 {s : ℕ} (hs : 1573 ≤ s) :
    epeakE s 578 < (1 + (8 / 3) * (2 / 3) ^ 578) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m578

theorem dc_neg_of_ge_m578 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 578)) / 16 + G / (64 * 3 ^ 578))
        + epeakE s 578)
    (hs : 1573 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m578

theorem threshold_m579 : epeakE 1576 579 < (1 + (8 / 3) * (2 / 3) ^ 579) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1576) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1576) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1576 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 578) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 579) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 580) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 579) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m579 {s : ℕ} (hs : 1576 ≤ s) :
    epeakE s 579 < (1 + (8 / 3) * (2 / 3) ^ 579) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m579

theorem dc_neg_of_ge_m579 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 579)) / 16 + G / (64 * 3 ^ 579))
        + epeakE s 579)
    (hs : 1576 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m579

theorem threshold_m580 : epeakE 1578 580 < (1 + (8 / 3) * (2 / 3) ^ 580) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1578) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1578) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1578 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 579) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 580) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 581) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 580) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m580 {s : ℕ} (hs : 1578 ≤ s) :
    epeakE s 580 < (1 + (8 / 3) * (2 / 3) ^ 580) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m580

theorem dc_neg_of_ge_m580 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 580)) / 16 + G / (64 * 3 ^ 580))
        + epeakE s 580)
    (hs : 1578 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m580

theorem threshold_m581 : epeakE 1581 581 < (1 + (8 / 3) * (2 / 3) ^ 581) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1581) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1581) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1581 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 580) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 581) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 582) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 581) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m581 {s : ℕ} (hs : 1581 ≤ s) :
    epeakE s 581 < (1 + (8 / 3) * (2 / 3) ^ 581) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m581

theorem dc_neg_of_ge_m581 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 581)) / 16 + G / (64 * 3 ^ 581))
        + epeakE s 581)
    (hs : 1581 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m581

theorem threshold_m582 : epeakE 1584 582 < (1 + (8 / 3) * (2 / 3) ^ 582) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1584) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1584) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1584 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 581) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 582) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 583) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 582) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m582 {s : ℕ} (hs : 1584 ≤ s) :
    epeakE s 582 < (1 + (8 / 3) * (2 / 3) ^ 582) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m582

theorem dc_neg_of_ge_m582 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 582)) / 16 + G / (64 * 3 ^ 582))
        + epeakE s 582)
    (hs : 1584 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m582

theorem threshold_m583 : epeakE 1587 583 < (1 + (8 / 3) * (2 / 3) ^ 583) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1587) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1587) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1587 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 582) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 583) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 584) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 583) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m583 {s : ℕ} (hs : 1587 ≤ s) :
    epeakE s 583 < (1 + (8 / 3) * (2 / 3) ^ 583) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m583

theorem dc_neg_of_ge_m583 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 583)) / 16 + G / (64 * 3 ^ 583))
        + epeakE s 583)
    (hs : 1587 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m583

end CollatzConjecture.EPeakDcThresholdsExt72
