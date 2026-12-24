import Collatz.Community.Ledger.EPeakDcThresholdsExt189

/- [lean-e] dc sign thresholds m=1720..1727 (minimal s1 exact-verified in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt215

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1720 : epeakE 4667 1720 < (1 + (8 / 3) * (2 / 3) ^ 1720) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4667) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4667) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4667 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1719) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1720) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1721) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1720) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1720 {s : ℕ} (hs : 4667 ≤ s) :
    epeakE s 1720 < (1 + (8 / 3) * (2 / 3) ^ 1720) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1720

theorem dc_neg_of_ge_m1720 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1720)) / 16 + G / (64 * 3 ^ 1720))
        + epeakE s 1720)
    (hs : 4667 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1720

theorem threshold_m1721 : epeakE 4670 1721 < (1 + (8 / 3) * (2 / 3) ^ 1721) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4670) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4670) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4670 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1720) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1721) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1722) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1721) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1721 {s : ℕ} (hs : 4670 ≤ s) :
    epeakE s 1721 < (1 + (8 / 3) * (2 / 3) ^ 1721) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1721

theorem dc_neg_of_ge_m1721 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1721)) / 16 + G / (64 * 3 ^ 1721))
        + epeakE s 1721)
    (hs : 4670 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1721

theorem threshold_m1722 : epeakE 4673 1722 < (1 + (8 / 3) * (2 / 3) ^ 1722) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4673) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4673) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4673 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1721) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1722) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1723) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1722) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1722 {s : ℕ} (hs : 4673 ≤ s) :
    epeakE s 1722 < (1 + (8 / 3) * (2 / 3) ^ 1722) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1722

theorem dc_neg_of_ge_m1722 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1722)) / 16 + G / (64 * 3 ^ 1722))
        + epeakE s 1722)
    (hs : 4673 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1722

theorem threshold_m1723 : epeakE 4675 1723 < (1 + (8 / 3) * (2 / 3) ^ 1723) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4675) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4675) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4675 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1722) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1723) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1724) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1723) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1723 {s : ℕ} (hs : 4675 ≤ s) :
    epeakE s 1723 < (1 + (8 / 3) * (2 / 3) ^ 1723) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1723

theorem dc_neg_of_ge_m1723 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1723)) / 16 + G / (64 * 3 ^ 1723))
        + epeakE s 1723)
    (hs : 4675 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1723

theorem threshold_m1724 : epeakE 4678 1724 < (1 + (8 / 3) * (2 / 3) ^ 1724) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4678) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4678) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4678 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1723) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1724) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1725) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1724) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1724 {s : ℕ} (hs : 4678 ≤ s) :
    epeakE s 1724 < (1 + (8 / 3) * (2 / 3) ^ 1724) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1724

theorem dc_neg_of_ge_m1724 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1724)) / 16 + G / (64 * 3 ^ 1724))
        + epeakE s 1724)
    (hs : 4678 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1724

theorem threshold_m1725 : epeakE 4681 1725 < (1 + (8 / 3) * (2 / 3) ^ 1725) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4681) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4681) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4681 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1724) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1725) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1726) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1725) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1725 {s : ℕ} (hs : 4681 ≤ s) :
    epeakE s 1725 < (1 + (8 / 3) * (2 / 3) ^ 1725) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1725

theorem dc_neg_of_ge_m1725 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1725)) / 16 + G / (64 * 3 ^ 1725))
        + epeakE s 1725)
    (hs : 4681 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1725

theorem threshold_m1726 : epeakE 4684 1726 < (1 + (8 / 3) * (2 / 3) ^ 1726) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4684) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4684) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4684 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1725) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1726) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1727) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1726) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1726 {s : ℕ} (hs : 4684 ≤ s) :
    epeakE s 1726 < (1 + (8 / 3) * (2 / 3) ^ 1726) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1726

theorem dc_neg_of_ge_m1726 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1726)) / 16 + G / (64 * 3 ^ 1726))
        + epeakE s 1726)
    (hs : 4684 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1726

theorem threshold_m1727 : epeakE 4686 1727 < (1 + (8 / 3) * (2 / 3) ^ 1727) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4686) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4686) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4686 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1726) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1727) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1728) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1727) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1727 {s : ℕ} (hs : 4686 ≤ s) :
    epeakE s 1727 < (1 + (8 / 3) * (2 / 3) ^ 1727) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1727

theorem dc_neg_of_ge_m1727 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1727)) / 16 + G / (64 * 3 ^ 1727))
        + epeakE s 1727)
    (hs : 4686 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1727

end CollatzConjecture.EPeakDcThresholdsExt215
