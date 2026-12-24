import Collatz.Community.Ledger.EPeakDcThresholdsExt171

-- [lean-e] dc sign thresholds m=1528..1535 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt171; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt191

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1528 : epeakE 4147 1528 < (1 + (8 / 3) * (2 / 3) ^ 1528) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4147) = (((108 / 125 : ℝ)) ^ 128) ^ 32 * ((108 / 125 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4147) = (((2 / 3 : ℝ)) ^ 128) ^ 32 * ((2 / 3 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4149) = (((2 : ℝ)) ^ 128) ^ 32 * ((2 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1527) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 119 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1528) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1529) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 121 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1528) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1528 {s : ℕ} (hs : 4147 ≤ s) :
    epeakE s 1528 < (1 + (8 / 3) * (2 / 3) ^ 1528) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1528

theorem dc_neg_of_ge_m1528 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1528)) / 16 + G / (64 * 3 ^ 1528))
        + epeakE s 1528)
    (hs : 4147 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1528

theorem threshold_m1529 : epeakE 4150 1529 < (1 + (8 / 3) * (2 / 3) ^ 1529) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4150) = (((108 / 125 : ℝ)) ^ 128) ^ 32 * ((108 / 125 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4150) = (((2 / 3 : ℝ)) ^ 128) ^ 32 * ((2 / 3 : ℝ)) ^ 54 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4152) = (((2 : ℝ)) ^ 128) ^ 32 * ((2 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1528) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1529) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 121 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1530) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 122 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1529) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 121 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1529 {s : ℕ} (hs : 4150 ≤ s) :
    epeakE s 1529 < (1 + (8 / 3) * (2 / 3) ^ 1529) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1529

theorem dc_neg_of_ge_m1529 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1529)) / 16 + G / (64 * 3 ^ 1529))
        + epeakE s 1529)
    (hs : 4150 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1529

theorem threshold_m1530 : epeakE 4152 1530 < (1 + (8 / 3) * (2 / 3) ^ 1530) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4152) = (((108 / 125 : ℝ)) ^ 128) ^ 32 * ((108 / 125 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4152) = (((2 / 3 : ℝ)) ^ 128) ^ 32 * ((2 / 3 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4154) = (((2 : ℝ)) ^ 128) ^ 32 * ((2 : ℝ)) ^ 58 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1529) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 121 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1530) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 122 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1531) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 123 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1530) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 122 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1530 {s : ℕ} (hs : 4152 ≤ s) :
    epeakE s 1530 < (1 + (8 / 3) * (2 / 3) ^ 1530) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1530

theorem dc_neg_of_ge_m1530 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1530)) / 16 + G / (64 * 3 ^ 1530))
        + epeakE s 1530)
    (hs : 4152 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1530

theorem threshold_m1531 : epeakE 4155 1531 < (1 + (8 / 3) * (2 / 3) ^ 1531) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4155) = (((108 / 125 : ℝ)) ^ 128) ^ 32 * ((108 / 125 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4155) = (((2 / 3 : ℝ)) ^ 128) ^ 32 * ((2 / 3 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4157) = (((2 : ℝ)) ^ 128) ^ 32 * ((2 : ℝ)) ^ 61 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1530) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 122 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1531) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 123 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1532) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 124 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1531) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 123 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1531 {s : ℕ} (hs : 4155 ≤ s) :
    epeakE s 1531 < (1 + (8 / 3) * (2 / 3) ^ 1531) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1531

theorem dc_neg_of_ge_m1531 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1531)) / 16 + G / (64 * 3 ^ 1531))
        + epeakE s 1531)
    (hs : 4155 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1531

theorem threshold_m1532 : epeakE 4158 1532 < (1 + (8 / 3) * (2 / 3) ^ 1532) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4158) = (((108 / 125 : ℝ)) ^ 128) ^ 32 * ((108 / 125 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4158) = (((2 / 3 : ℝ)) ^ 128) ^ 32 * ((2 / 3 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4160) = (((2 : ℝ)) ^ 128) ^ 32 * ((2 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1531) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 123 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1532) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 124 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1533) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 125 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1532) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 124 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1532 {s : ℕ} (hs : 4158 ≤ s) :
    epeakE s 1532 < (1 + (8 / 3) * (2 / 3) ^ 1532) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1532

theorem dc_neg_of_ge_m1532 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1532)) / 16 + G / (64 * 3 ^ 1532))
        + epeakE s 1532)
    (hs : 4158 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1532

theorem threshold_m1533 : epeakE 4161 1533 < (1 + (8 / 3) * (2 / 3) ^ 1533) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4161) = (((108 / 125 : ℝ)) ^ 128) ^ 32 * ((108 / 125 : ℝ)) ^ 65 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4161) = (((2 / 3 : ℝ)) ^ 128) ^ 32 * ((2 / 3 : ℝ)) ^ 65 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4163) = (((2 : ℝ)) ^ 128) ^ 32 * ((2 : ℝ)) ^ 67 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1532) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 124 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1533) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 125 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1534) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 126 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1533) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 125 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1533 {s : ℕ} (hs : 4161 ≤ s) :
    epeakE s 1533 < (1 + (8 / 3) * (2 / 3) ^ 1533) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1533

theorem dc_neg_of_ge_m1533 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1533)) / 16 + G / (64 * 3 ^ 1533))
        + epeakE s 1533)
    (hs : 4161 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1533

theorem threshold_m1534 : epeakE 4163 1534 < (1 + (8 / 3) * (2 / 3) ^ 1534) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4163) = (((108 / 125 : ℝ)) ^ 128) ^ 32 * ((108 / 125 : ℝ)) ^ 67 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4163) = (((2 / 3 : ℝ)) ^ 128) ^ 32 * ((2 / 3 : ℝ)) ^ 67 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4165) = (((2 : ℝ)) ^ 128) ^ 32 * ((2 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1533) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 125 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1534) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 126 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1535) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 127 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1534) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 126 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1534 {s : ℕ} (hs : 4163 ≤ s) :
    epeakE s 1534 < (1 + (8 / 3) * (2 / 3) ^ 1534) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1534

theorem dc_neg_of_ge_m1534 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1534)) / 16 + G / (64 * 3 ^ 1534))
        + epeakE s 1534)
    (hs : 4163 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1534

theorem threshold_m1535 : epeakE 4166 1535 < (1 + (8 / 3) * (2 / 3) ^ 1535) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 4166) = (((108 / 125 : ℝ)) ^ 128) ^ 32 * ((108 / 125 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 4166) = (((2 / 3 : ℝ)) ^ 128) ^ 32 * ((2 / 3 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 4168) = (((2 : ℝ)) ^ 128) ^ 32 * ((2 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1534) = (((2 : ℝ)) ^ 128) ^ 11 * ((2 : ℝ)) ^ 126 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1535) = (((3 : ℝ)) ^ 128) ^ 11 * ((3 : ℝ)) ^ 127 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1536) = (((3 : ℝ)) ^ 128) ^ 12 * ((3 : ℝ)) ^ 0 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1535) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 127 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1535 {s : ℕ} (hs : 4166 ≤ s) :
    epeakE s 1535 < (1 + (8 / 3) * (2 / 3) ^ 1535) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1535

theorem dc_neg_of_ge_m1535 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1535)) / 16 + G / (64 * 3 ^ 1535))
        + epeakE s 1535)
    (hs : 4166 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1535

end CollatzConjecture.EPeakDcThresholdsExt191
