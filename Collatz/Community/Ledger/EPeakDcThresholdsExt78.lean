import Collatz.Community.Ledger.EPeakDcThresholdsExt75

-- [lean-e] dc sign thresholds m=624..631 (minimal s1 as stated in part,
-- exact-verified pattern), all-s corollaries and dc_neg consumers.
-- Importing landed EPeakDcThresholdsExt75 (Ext77 not yet landed; proof
-- uses only epeakE + Ext2 lemmas, precedent Ext72).
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt78

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m624 : epeakE 1698 624 < (1 + (8 / 3) * (2 / 3) ^ 624) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1698) = (((108 / 125 : ℝ)) ^ 128) ^ 13 * ((108 / 125 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1698) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1698 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 623) = (((2 : ℝ)) ^ 128) ^ 4 * ((2 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 624) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 625) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 624) = (((2 / 3 : ℝ)) ^ 128) ^ 4 * ((2 / 3 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m624 {s : ℕ} (hs : 1698 ≤ s) :
    epeakE s 624 < (1 + (8 / 3) * (2 / 3) ^ 624) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m624

theorem dc_neg_of_ge_m624 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 624)) / 16 + G / (64 * 3 ^ 624))
        + epeakE s 624)
    (hs : 1698 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m624


theorem threshold_m625 : epeakE 1700 625 < (1 + (8 / 3) * (2 / 3) ^ 625) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1700) = (((108 / 125 : ℝ)) ^ 128) ^ 13 * ((108 / 125 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1700) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1700 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 624) = (((2 : ℝ)) ^ 128) ^ 4 * ((2 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 625) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 626) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 625) = (((2 / 3 : ℝ)) ^ 128) ^ 4 * ((2 / 3 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m625 {s : ℕ} (hs : 1700 ≤ s) :
    epeakE s 625 < (1 + (8 / 3) * (2 / 3) ^ 625) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m625

theorem dc_neg_of_ge_m625 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 625)) / 16 + G / (64 * 3 ^ 625))
        + epeakE s 625)
    (hs : 1700 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m625


theorem threshold_m626 : epeakE 1703 626 < (1 + (8 / 3) * (2 / 3) ^ 626) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1703) = (((108 / 125 : ℝ)) ^ 128) ^ 13 * ((108 / 125 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1703) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1703 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 625) = (((2 : ℝ)) ^ 128) ^ 4 * ((2 : ℝ)) ^ 113 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 626) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 627) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 626) = (((2 / 3 : ℝ)) ^ 128) ^ 4 * ((2 / 3 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m626 {s : ℕ} (hs : 1703 ≤ s) :
    epeakE s 626 < (1 + (8 / 3) * (2 / 3) ^ 626) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m626

theorem dc_neg_of_ge_m626 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 626)) / 16 + G / (64 * 3 ^ 626))
        + epeakE s 626)
    (hs : 1703 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m626


theorem threshold_m627 : epeakE 1706 627 < (1 + (8 / 3) * (2 / 3) ^ 627) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1706) = (((108 / 125 : ℝ)) ^ 128) ^ 13 * ((108 / 125 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1706) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1706 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 626) = (((2 : ℝ)) ^ 128) ^ 4 * ((2 : ℝ)) ^ 114 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 627) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 628) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 627) = (((2 / 3 : ℝ)) ^ 128) ^ 4 * ((2 / 3 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m627 {s : ℕ} (hs : 1706 ≤ s) :
    epeakE s 627 < (1 + (8 / 3) * (2 / 3) ^ 627) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m627

theorem dc_neg_of_ge_m627 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 627)) / 16 + G / (64 * 3 ^ 627))
        + epeakE s 627)
    (hs : 1706 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m627


theorem threshold_m628 : epeakE 1708 628 < (1 + (8 / 3) * (2 / 3) ^ 628) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1708) = (((108 / 125 : ℝ)) ^ 128) ^ 13 * ((108 / 125 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1708) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1708 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 627) = (((2 : ℝ)) ^ 128) ^ 4 * ((2 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 628) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 629) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 628) = (((2 / 3 : ℝ)) ^ 128) ^ 4 * ((2 / 3 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m628 {s : ℕ} (hs : 1708 ≤ s) :
    epeakE s 628 < (1 + (8 / 3) * (2 / 3) ^ 628) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m628

theorem dc_neg_of_ge_m628 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 628)) / 16 + G / (64 * 3 ^ 628))
        + epeakE s 628)
    (hs : 1708 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m628


theorem threshold_m629 : epeakE 1711 629 < (1 + (8 / 3) * (2 / 3) ^ 629) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1711) = (((108 / 125 : ℝ)) ^ 128) ^ 13 * ((108 / 125 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1711) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1711 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 628) = (((2 : ℝ)) ^ 128) ^ 4 * ((2 : ℝ)) ^ 116 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 629) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 630) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 629) = (((2 / 3 : ℝ)) ^ 128) ^ 4 * ((2 / 3 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m629 {s : ℕ} (hs : 1711 ≤ s) :
    epeakE s 629 < (1 + (8 / 3) * (2 / 3) ^ 629) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m629

theorem dc_neg_of_ge_m629 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 629)) / 16 + G / (64 * 3 ^ 629))
        + epeakE s 629)
    (hs : 1711 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m629


theorem threshold_m630 : epeakE 1714 630 < (1 + (8 / 3) * (2 / 3) ^ 630) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1714) = (((108 / 125 : ℝ)) ^ 128) ^ 13 * ((108 / 125 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1714) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1714 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 629) = (((2 : ℝ)) ^ 128) ^ 4 * ((2 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 630) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 631) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 630) = (((2 / 3 : ℝ)) ^ 128) ^ 4 * ((2 / 3 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m630 {s : ℕ} (hs : 1714 ≤ s) :
    epeakE s 630 < (1 + (8 / 3) * (2 / 3) ^ 630) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m630

theorem dc_neg_of_ge_m630 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 630)) / 16 + G / (64 * 3 ^ 630))
        + epeakE s 630)
    (hs : 1714 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m630


theorem threshold_m631 : epeakE 1717 631 < (1 + (8 / 3) * (2 / 3) ^ 631) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1717) = (((108 / 125 : ℝ)) ^ 128) ^ 13 * ((108 / 125 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1717) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1717 + 2)) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 630) = (((2 : ℝ)) ^ 128) ^ 4 * ((2 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 631) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 632) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 631) = (((2 / 3 : ℝ)) ^ 128) ^ 4 * ((2 / 3 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m631 {s : ℕ} (hs : 1717 ≤ s) :
    epeakE s 631 < (1 + (8 / 3) * (2 / 3) ^ 631) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m631

theorem dc_neg_of_ge_m631 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 631)) / 16 + G / (64 * 3 ^ 631))
        + epeakE s 631)
    (hs : 1717 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m631


end CollatzConjecture.EPeakDcThresholdsExt78
