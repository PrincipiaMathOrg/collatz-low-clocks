import Collatz.Community.Ledger.EPeakDcThresholdsExt89

/- [lean-e] dc sign thresholds m=720..727 (minimal s1 exact-verified in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt90

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m720 : epeakE 1958 720 < (1 + (8 / 3) * (2 / 3) ^ 720) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1958) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1958) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1958 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 719) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 720) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 721) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 720) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m720 {s : ℕ} (hs : 1958 ≤ s) :
    epeakE s 720 < (1 + (8 / 3) * (2 / 3) ^ 720) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m720

theorem dc_neg_of_ge_m720 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 720)) / 16 + G / (64 * 3 ^ 720))
        + epeakE s 720)
    (hs : 1958 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m720

theorem threshold_m721 : epeakE 1960 721 < (1 + (8 / 3) * (2 / 3) ^ 721) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1960) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1960) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1960 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 720) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 721) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 722) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 721) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m721 {s : ℕ} (hs : 1960 ≤ s) :
    epeakE s 721 < (1 + (8 / 3) * (2 / 3) ^ 721) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m721

theorem dc_neg_of_ge_m721 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 721)) / 16 + G / (64 * 3 ^ 721))
        + epeakE s 721)
    (hs : 1960 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m721

theorem threshold_m722 : epeakE 1963 722 < (1 + (8 / 3) * (2 / 3) ^ 722) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1963) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1963) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1963 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 721) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 722) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 723) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 722) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m722 {s : ℕ} (hs : 1963 ≤ s) :
    epeakE s 722 < (1 + (8 / 3) * (2 / 3) ^ 722) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m722

theorem dc_neg_of_ge_m722 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 722)) / 16 + G / (64 * 3 ^ 722))
        + epeakE s 722)
    (hs : 1963 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m722

theorem threshold_m723 : epeakE 1966 723 < (1 + (8 / 3) * (2 / 3) ^ 723) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1966) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1966) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1966 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 722) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 723) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 724) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 723) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m723 {s : ℕ} (hs : 1966 ≤ s) :
    epeakE s 723 < (1 + (8 / 3) * (2 / 3) ^ 723) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m723

theorem dc_neg_of_ge_m723 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 723)) / 16 + G / (64 * 3 ^ 723))
        + epeakE s 723)
    (hs : 1966 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m723

theorem threshold_m724 : epeakE 1969 724 < (1 + (8 / 3) * (2 / 3) ^ 724) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1969) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1969) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1969 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 723) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 724) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 725) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 724) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m724 {s : ℕ} (hs : 1969 ≤ s) :
    epeakE s 724 < (1 + (8 / 3) * (2 / 3) ^ 724) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m724

theorem dc_neg_of_ge_m724 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 724)) / 16 + G / (64 * 3 ^ 724))
        + epeakE s 724)
    (hs : 1969 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m724

theorem threshold_m725 : epeakE 1971 725 < (1 + (8 / 3) * (2 / 3) ^ 725) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1971) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1971) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1971 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 724) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 725) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 726) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 725) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m725 {s : ℕ} (hs : 1971 ≤ s) :
    epeakE s 725 < (1 + (8 / 3) * (2 / 3) ^ 725) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m725

theorem dc_neg_of_ge_m725 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 725)) / 16 + G / (64 * 3 ^ 725))
        + epeakE s 725)
    (hs : 1971 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m725

theorem threshold_m726 : epeakE 1974 726 < (1 + (8 / 3) * (2 / 3) ^ 726) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1974) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1974) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1974 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 725) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 726) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 727) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 726) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m726 {s : ℕ} (hs : 1974 ≤ s) :
    epeakE s 726 < (1 + (8 / 3) * (2 / 3) ^ 726) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m726

theorem dc_neg_of_ge_m726 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 726)) / 16 + G / (64 * 3 ^ 726))
        + epeakE s 726)
    (hs : 1974 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m726

theorem threshold_m727 : epeakE 1977 727 < (1 + (8 / 3) * (2 / 3) ^ 727) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1977) = ((108 / 125 : ℝ) ^ 128) ^ 15 * (108 / 125 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1977) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1977 + 2)) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 726) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 727) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 728) = ((3 : ℝ) ^ 128) ^ 5 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 727) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m727 {s : ℕ} (hs : 1977 ≤ s) :
    epeakE s 727 < (1 + (8 / 3) * (2 / 3) ^ 727) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m727

theorem dc_neg_of_ge_m727 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 727)) / 16 + G / (64 * 3 ^ 727))
        + epeakE s 727)
    (hs : 1977 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m727

end CollatzConjecture.EPeakDcThresholdsExt90
