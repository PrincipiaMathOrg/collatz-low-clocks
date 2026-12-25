import Collatz.Community.Ledger.EPeakDcThresholdsExt194

/- [lean-e] dc sign thresholds m=1624..1631 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt203

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1624 : epeakE 4407 1624 < (1 + (8 / 3) * (2 / 3) ^ 1624) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4407) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4407) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4407 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1623) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1624) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1625) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1624) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1624 {s : ℕ} (hs : 4407 ≤ s) :
    epeakE s 1624 < (1 + (8 / 3) * (2 / 3) ^ 1624) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1624

theorem dc_neg_of_ge_m1624 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1624)) / 16 + G / (64 * 3 ^ 1624))
        + epeakE s 1624)
    (hs : 4407 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1624

theorem threshold_m1625 : epeakE 4410 1625 < (1 + (8 / 3) * (2 / 3) ^ 1625) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4410) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4410) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4410 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1624) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1625) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1626) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1625) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1625 {s : ℕ} (hs : 4410 ≤ s) :
    epeakE s 1625 < (1 + (8 / 3) * (2 / 3) ^ 1625) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1625

theorem dc_neg_of_ge_m1625 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1625)) / 16 + G / (64 * 3 ^ 1625))
        + epeakE s 1625)
    (hs : 4410 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1625

theorem threshold_m1626 : epeakE 4413 1626 < (1 + (8 / 3) * (2 / 3) ^ 1626) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4413) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4413) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4413 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1625) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1626) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1627) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1626) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1626 {s : ℕ} (hs : 4413 ≤ s) :
    epeakE s 1626 < (1 + (8 / 3) * (2 / 3) ^ 1626) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1626

theorem dc_neg_of_ge_m1626 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1626)) / 16 + G / (64 * 3 ^ 1626))
        + epeakE s 1626)
    (hs : 4413 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1626

theorem threshold_m1627 : epeakE 4415 1627 < (1 + (8 / 3) * (2 / 3) ^ 1627) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4415) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4415) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4415 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1626) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1627) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1628) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1627) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1627 {s : ℕ} (hs : 4415 ≤ s) :
    epeakE s 1627 < (1 + (8 / 3) * (2 / 3) ^ 1627) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1627

theorem dc_neg_of_ge_m1627 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1627)) / 16 + G / (64 * 3 ^ 1627))
        + epeakE s 1627)
    (hs : 4415 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1627

theorem threshold_m1628 : epeakE 4418 1628 < (1 + (8 / 3) * (2 / 3) ^ 1628) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4418) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4418) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4418 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1627) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1628) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1629) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1628) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1628 {s : ℕ} (hs : 4418 ≤ s) :
    epeakE s 1628 < (1 + (8 / 3) * (2 / 3) ^ 1628) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1628

theorem dc_neg_of_ge_m1628 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1628)) / 16 + G / (64 * 3 ^ 1628))
        + epeakE s 1628)
    (hs : 4418 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1628

theorem threshold_m1629 : epeakE 4421 1629 < (1 + (8 / 3) * (2 / 3) ^ 1629) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4421) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4421) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4421 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1628) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1629) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1630) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1629) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1629 {s : ℕ} (hs : 4421 ≤ s) :
    epeakE s 1629 < (1 + (8 / 3) * (2 / 3) ^ 1629) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1629

theorem dc_neg_of_ge_m1629 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1629)) / 16 + G / (64 * 3 ^ 1629))
        + epeakE s 1629)
    (hs : 4421 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1629

theorem threshold_m1630 : epeakE 4423 1630 < (1 + (8 / 3) * (2 / 3) ^ 1630) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4423) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4423) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4423 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1629) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1630) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1631) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1630) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1630 {s : ℕ} (hs : 4423 ≤ s) :
    epeakE s 1630 < (1 + (8 / 3) * (2 / 3) ^ 1630) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1630

theorem dc_neg_of_ge_m1630 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1630)) / 16 + G / (64 * 3 ^ 1630))
        + epeakE s 1630)
    (hs : 4423 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1630

theorem threshold_m1631 : epeakE 4426 1631 < (1 + (8 / 3) * (2 / 3) ^ 1631) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4426) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4426) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4426 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1630) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1631) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1632) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1631) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1631 {s : ℕ} (hs : 4426 ≤ s) :
    epeakE s 1631 < (1 + (8 / 3) * (2 / 3) ^ 1631) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1631

theorem dc_neg_of_ge_m1631 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1631)) / 16 + G / (64 * 3 ^ 1631))
        + epeakE s 1631)
    (hs : 4426 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1631

end CollatzConjecture.EPeakDcThresholdsExt203
