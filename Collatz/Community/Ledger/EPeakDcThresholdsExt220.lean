import Collatz.Community.Ledger.EPeakDcThresholdsExt206

-- [lean-e] dc sign thresholds m=1760..1767 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt206; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt220

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1760 : epeakE 4776 1760 < (1 + (8 / 3) * (2 / 3) ^ 1760) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4776) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4776) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4778) = (((2 : ℝ)) ^ 128) ^ 37 * ((2 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1759) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 95 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1760) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 96 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1761) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1760) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 96 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1760 {s : ℕ} (hs : 4776 ≤ s) :
    epeakE s 1760 < (1 + (8 / 3) * (2 / 3) ^ 1760) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1760

theorem dc_neg_of_ge_m1760 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1760)) / 16 + G / (64 * 3 ^ 1760))
        + epeakE s 1760)
    (hs : 4776 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1760

theorem threshold_m1761 : epeakE 4778 1761 < (1 + (8 / 3) * (2 / 3) ^ 1761) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4778) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4778) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4780) = (((2 : ℝ)) ^ 128) ^ 37 * ((2 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1760) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 96 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1761) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1762) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 98 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1761) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1761 {s : ℕ} (hs : 4778 ≤ s) :
    epeakE s 1761 < (1 + (8 / 3) * (2 / 3) ^ 1761) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1761

theorem dc_neg_of_ge_m1761 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1761)) / 16 + G / (64 * 3 ^ 1761))
        + epeakE s 1761)
    (hs : 4778 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1761

theorem threshold_m1762 : epeakE 4781 1762 < (1 + (8 / 3) * (2 / 3) ^ 1762) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4781) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4781) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4783) = (((2 : ℝ)) ^ 128) ^ 37 * ((2 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1761) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 97 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1762) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 98 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1763) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1762) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 98 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1762 {s : ℕ} (hs : 4781 ≤ s) :
    epeakE s 1762 < (1 + (8 / 3) * (2 / 3) ^ 1762) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1762

theorem dc_neg_of_ge_m1762 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1762)) / 16 + G / (64 * 3 ^ 1762))
        + epeakE s 1762)
    (hs : 4781 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1762

theorem threshold_m1763 : epeakE 4784 1763 < (1 + (8 / 3) * (2 / 3) ^ 1763) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4784) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4784) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4786) = (((2 : ℝ)) ^ 128) ^ 37 * ((2 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1762) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 98 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1763) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1764) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 100 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1763) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1763 {s : ℕ} (hs : 4784 ≤ s) :
    epeakE s 1763 < (1 + (8 / 3) * (2 / 3) ^ 1763) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1763

theorem dc_neg_of_ge_m1763 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1763)) / 16 + G / (64 * 3 ^ 1763))
        + epeakE s 1763)
    (hs : 4784 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1763

theorem threshold_m1764 : epeakE 4786 1764 < (1 + (8 / 3) * (2 / 3) ^ 1764) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4786) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4786) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4788) = (((2 : ℝ)) ^ 128) ^ 37 * ((2 : ℝ)) ^ 52 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1763) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 99 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1764) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 100 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1765) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1764) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 100 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1764 {s : ℕ} (hs : 4786 ≤ s) :
    epeakE s 1764 < (1 + (8 / 3) * (2 / 3) ^ 1764) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1764

theorem dc_neg_of_ge_m1764 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1764)) / 16 + G / (64 * 3 ^ 1764))
        + epeakE s 1764)
    (hs : 4786 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1764

theorem threshold_m1765 : epeakE 4789 1765 < (1 + (8 / 3) * (2 / 3) ^ 1765) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4789) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4789) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4791) = (((2 : ℝ)) ^ 128) ^ 37 * ((2 : ℝ)) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1764) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 100 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1765) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1766) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1765) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1765 {s : ℕ} (hs : 4789 ≤ s) :
    epeakE s 1765 < (1 + (8 / 3) * (2 / 3) ^ 1765) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1765

theorem dc_neg_of_ge_m1765 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1765)) / 16 + G / (64 * 3 ^ 1765))
        + epeakE s 1765)
    (hs : 4789 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1765

theorem threshold_m1766 : epeakE 4792 1766 < (1 + (8 / 3) * (2 / 3) ^ 1766) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4792) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4792) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4794) = (((2 : ℝ)) ^ 128) ^ 37 * ((2 : ℝ)) ^ 58 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1765) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1766) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1767) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 103 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1766) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1766 {s : ℕ} (hs : 4792 ≤ s) :
    epeakE s 1766 < (1 + (8 / 3) * (2 / 3) ^ 1766) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1766

theorem dc_neg_of_ge_m1766 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1766)) / 16 + G / (64 * 3 ^ 1766))
        + epeakE s 1766)
    (hs : 4792 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1766

theorem threshold_m1767 : epeakE 4795 1767 < (1 + (8 / 3) * (2 / 3) ^ 1767) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4795) = (((108 / 125 : ℝ)) ^ 128) ^ 37 * ((108 / 125 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4795) = (((2 / 3 : ℝ)) ^ 128) ^ 37 * ((2 / 3 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4797) = (((2 : ℝ)) ^ 128) ^ 37 * ((2 : ℝ)) ^ 61 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1766) = (((2 : ℝ)) ^ 128) ^ 13 * ((2 : ℝ)) ^ 102 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1767) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 103 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1768) = (((3 : ℝ)) ^ 128) ^ 13 * ((3 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1767) = (((2 / 3 : ℝ)) ^ 128) ^ 13 * ((2 / 3 : ℝ)) ^ 103 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1767 {s : ℕ} (hs : 4795 ≤ s) :
    epeakE s 1767 < (1 + (8 / 3) * (2 / 3) ^ 1767) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1767

theorem dc_neg_of_ge_m1767 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1767)) / 16 + G / (64 * 3 ^ 1767))
        + epeakE s 1767)
    (hs : 4795 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1767

end CollatzConjecture.EPeakDcThresholdsExt220
