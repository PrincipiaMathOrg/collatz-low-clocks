import Collatz.Community.Ledger.EPeakDcThresholdsExt70

/- [lean-e] dc sign thresholds m=584..591 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext72 held/unlanded at claim time, so imports landed Ext70 (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt73

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m584 : epeakE 1589 584 < (1 + (8 / 3) * (2 / 3) ^ 584) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1589) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1589) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1589 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 583) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 584) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 585) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 584) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m584 {s : ℕ} (hs : 1589 ≤ s) :
    epeakE s 584 < (1 + (8 / 3) * (2 / 3) ^ 584) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m584

theorem dc_neg_of_ge_m584 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 584)) / 16 + G / (64 * 3 ^ 584))
        + epeakE s 584)
    (hs : 1589 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m584

theorem threshold_m585 : epeakE 1592 585 < (1 + (8 / 3) * (2 / 3) ^ 585) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1592) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1592) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1592 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 584) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 585) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 586) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 585) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m585 {s : ℕ} (hs : 1592 ≤ s) :
    epeakE s 585 < (1 + (8 / 3) * (2 / 3) ^ 585) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m585

theorem dc_neg_of_ge_m585 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 585)) / 16 + G / (64 * 3 ^ 585))
        + epeakE s 585)
    (hs : 1592 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m585

theorem threshold_m586 : epeakE 1595 586 < (1 + (8 / 3) * (2 / 3) ^ 586) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1595) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1595) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1595 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 585) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 586) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 587) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 586) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m586 {s : ℕ} (hs : 1595 ≤ s) :
    epeakE s 586 < (1 + (8 / 3) * (2 / 3) ^ 586) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m586

theorem dc_neg_of_ge_m586 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 586)) / 16 + G / (64 * 3 ^ 586))
        + epeakE s 586)
    (hs : 1595 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m586

theorem threshold_m587 : epeakE 1597 587 < (1 + (8 / 3) * (2 / 3) ^ 587) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1597) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1597) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1597 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 586) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 587) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 588) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 587) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m587 {s : ℕ} (hs : 1597 ≤ s) :
    epeakE s 587 < (1 + (8 / 3) * (2 / 3) ^ 587) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m587

theorem dc_neg_of_ge_m587 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 587)) / 16 + G / (64 * 3 ^ 587))
        + epeakE s 587)
    (hs : 1597 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m587

theorem threshold_m588 : epeakE 1600 588 < (1 + (8 / 3) * (2 / 3) ^ 588) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1600) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1600) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1600 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 587) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 588) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 589) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 588) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m588 {s : ℕ} (hs : 1600 ≤ s) :
    epeakE s 588 < (1 + (8 / 3) * (2 / 3) ^ 588) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m588

theorem dc_neg_of_ge_m588 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 588)) / 16 + G / (64 * 3 ^ 588))
        + epeakE s 588)
    (hs : 1600 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m588

theorem threshold_m589 : epeakE 1603 589 < (1 + (8 / 3) * (2 / 3) ^ 589) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1603) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1603) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1603 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 588) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 589) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 590) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 589) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m589 {s : ℕ} (hs : 1603 ≤ s) :
    epeakE s 589 < (1 + (8 / 3) * (2 / 3) ^ 589) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m589

theorem dc_neg_of_ge_m589 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 589)) / 16 + G / (64 * 3 ^ 589))
        + epeakE s 589)
    (hs : 1603 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m589

theorem threshold_m590 : epeakE 1606 590 < (1 + (8 / 3) * (2 / 3) ^ 590) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1606) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1606) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1606 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 589) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 590) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 591) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 590) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m590 {s : ℕ} (hs : 1606 ≤ s) :
    epeakE s 590 < (1 + (8 / 3) * (2 / 3) ^ 590) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m590

theorem dc_neg_of_ge_m590 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 590)) / 16 + G / (64 * 3 ^ 590))
        + epeakE s 590)
    (hs : 1606 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m590

theorem threshold_m591 : epeakE 1608 591 < (1 + (8 / 3) * (2 / 3) ^ 591) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1608) = ((108 / 125 : ℝ) ^ 128) ^ 12 * (108 / 125 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1608) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1608 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 590) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 591) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 592) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 591) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m591 {s : ℕ} (hs : 1608 ≤ s) :
    epeakE s 591 < (1 + (8 / 3) * (2 / 3) ^ 591) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m591

theorem dc_neg_of_ge_m591 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 591)) / 16 + G / (64 * 3 ^ 591))
        + epeakE s 591)
    (hs : 1608 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m591

end CollatzConjecture.EPeakDcThresholdsExt73
