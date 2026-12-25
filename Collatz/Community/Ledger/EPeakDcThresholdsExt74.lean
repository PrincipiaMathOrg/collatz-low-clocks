import Collatz.Community.Ledger.EPeakDcThresholdsExt70

-- [lean-e] dc sign thresholds m=592..599 (minimal s1 as stated in part,
-- exact-verified pattern), all-s corollaries and dc_neg consumers.
-- Importing landed EPeakDcThresholdsExt70 (Ext73 not yet landed; proof
-- uses only epeakE + Ext2 lemmas, precedent Ext72 importing Ext70).
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt74

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m592 : epeakE 1611 592 < (1 + (8 / 3) * (2 / 3) ^ 592) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1611) = (((108 / 125 : ℝ)) ^ 128) ^ 12 * ((108 / 125 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1611) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1611 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 591) = (((2 : ℝ)) ^ 128) ^ 4 * ((2 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 592) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 593) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 592) = (((2 / 3 : ℝ)) ^ 128) ^ 4 * ((2 / 3 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m592 {s : ℕ} (hs : 1611 ≤ s) :
    epeakE s 592 < (1 + (8 / 3) * (2 / 3) ^ 592) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m592

theorem dc_neg_of_ge_m592 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 592)) / 16 + G / (64 * 3 ^ 592))
        + epeakE s 592)
    (hs : 1611 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m592


theorem threshold_m593 : epeakE 1614 593 < (1 + (8 / 3) * (2 / 3) ^ 593) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1614) = (((108 / 125 : ℝ)) ^ 128) ^ 12 * ((108 / 125 : ℝ)) ^ 78 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1614) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1614 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 592) = (((2 : ℝ)) ^ 128) ^ 4 * ((2 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 593) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 594) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 593) = (((2 / 3 : ℝ)) ^ 128) ^ 4 * ((2 / 3 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m593 {s : ℕ} (hs : 1614 ≤ s) :
    epeakE s 593 < (1 + (8 / 3) * (2 / 3) ^ 593) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m593

theorem dc_neg_of_ge_m593 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 593)) / 16 + G / (64 * 3 ^ 593))
        + epeakE s 593)
    (hs : 1614 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m593


theorem threshold_m594 : epeakE 1616 594 < (1 + (8 / 3) * (2 / 3) ^ 594) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1616) = (((108 / 125 : ℝ)) ^ 128) ^ 12 * ((108 / 125 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1616) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1616 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 593) = (((2 : ℝ)) ^ 128) ^ 4 * ((2 : ℝ)) ^ 81 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 594) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 595) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 594) = (((2 / 3 : ℝ)) ^ 128) ^ 4 * ((2 / 3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m594 {s : ℕ} (hs : 1616 ≤ s) :
    epeakE s 594 < (1 + (8 / 3) * (2 / 3) ^ 594) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m594

theorem dc_neg_of_ge_m594 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 594)) / 16 + G / (64 * 3 ^ 594))
        + epeakE s 594)
    (hs : 1616 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m594


theorem threshold_m595 : epeakE 1619 595 < (1 + (8 / 3) * (2 / 3) ^ 595) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1619) = (((108 / 125 : ℝ)) ^ 128) ^ 12 * ((108 / 125 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1619) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1619 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 594) = (((2 : ℝ)) ^ 128) ^ 4 * ((2 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 595) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 596) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 595) = (((2 / 3 : ℝ)) ^ 128) ^ 4 * ((2 / 3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m595 {s : ℕ} (hs : 1619 ≤ s) :
    epeakE s 595 < (1 + (8 / 3) * (2 / 3) ^ 595) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m595

theorem dc_neg_of_ge_m595 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 595)) / 16 + G / (64 * 3 ^ 595))
        + epeakE s 595)
    (hs : 1619 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m595


theorem threshold_m596 : epeakE 1622 596 < (1 + (8 / 3) * (2 / 3) ^ 596) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1622) = (((108 / 125 : ℝ)) ^ 128) ^ 12 * ((108 / 125 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1622) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1622 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 595) = (((2 : ℝ)) ^ 128) ^ 4 * ((2 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 596) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 597) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 596) = (((2 / 3 : ℝ)) ^ 128) ^ 4 * ((2 / 3 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m596 {s : ℕ} (hs : 1622 ≤ s) :
    epeakE s 596 < (1 + (8 / 3) * (2 / 3) ^ 596) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m596

theorem dc_neg_of_ge_m596 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 596)) / 16 + G / (64 * 3 ^ 596))
        + epeakE s 596)
    (hs : 1622 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m596


theorem threshold_m597 : epeakE 1624 597 < (1 + (8 / 3) * (2 / 3) ^ 597) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1624) = (((108 / 125 : ℝ)) ^ 128) ^ 12 * ((108 / 125 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1624) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1624 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 596) = (((2 : ℝ)) ^ 128) ^ 4 * ((2 : ℝ)) ^ 84 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 597) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 598) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 597) = (((2 / 3 : ℝ)) ^ 128) ^ 4 * ((2 / 3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m597 {s : ℕ} (hs : 1624 ≤ s) :
    epeakE s 597 < (1 + (8 / 3) * (2 / 3) ^ 597) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m597

theorem dc_neg_of_ge_m597 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 597)) / 16 + G / (64 * 3 ^ 597))
        + epeakE s 597)
    (hs : 1624 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m597


theorem threshold_m598 : epeakE 1627 598 < (1 + (8 / 3) * (2 / 3) ^ 598) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1627) = (((108 / 125 : ℝ)) ^ 128) ^ 12 * ((108 / 125 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1627) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1627 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 597) = (((2 : ℝ)) ^ 128) ^ 4 * ((2 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 598) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 599) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 598) = (((2 / 3 : ℝ)) ^ 128) ^ 4 * ((2 / 3 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m598 {s : ℕ} (hs : 1627 ≤ s) :
    epeakE s 598 < (1 + (8 / 3) * (2 / 3) ^ 598) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m598

theorem dc_neg_of_ge_m598 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 598)) / 16 + G / (64 * 3 ^ 598))
        + epeakE s 598)
    (hs : 1627 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m598


theorem threshold_m599 : epeakE 1630 599 < (1 + (8 / 3) * (2 / 3) ^ 599) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 1630) = (((108 / 125 : ℝ)) ^ 128) ^ 12 * ((108 / 125 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1630) = (((2 / 3 : ℝ)) ^ 128) ^ 12 * ((2 / 3 : ℝ)) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1630 + 2)) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 598) = (((2 : ℝ)) ^ 128) ^ 4 * ((2 : ℝ)) ^ 86 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 599) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 600) = (((3 : ℝ)) ^ 128) ^ 4 * ((3 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 599) = (((2 / 3 : ℝ)) ^ 128) ^ 4 * ((2 / 3 : ℝ)) ^ 87 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m599 {s : ℕ} (hs : 1630 ≤ s) :
    epeakE s 599 < (1 + (8 / 3) * (2 / 3) ^ 599) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m599

theorem dc_neg_of_ge_m599 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 599)) / 16 + G / (64 * 3 ^ 599))
        + epeakE s 599)
    (hs : 1630 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m599


end CollatzConjecture.EPeakDcThresholdsExt74
