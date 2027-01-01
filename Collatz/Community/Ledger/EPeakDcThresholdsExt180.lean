import Collatz.Community.Ledger.EPeakDcThresholdsExt167

-- [lean-e] dc sign thresholds m=1440..1447 (s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt167; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt180

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1440 : epeakE 3909 1440 < (1 + (8 / 3) * (2 / 3) ^ 1440) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3909) = (((108 / 125 : ℝ)) ^ 128) ^ 30 * ((108 / 125 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3909) = (((2 / 3 : ℝ)) ^ 128) ^ 30 * ((2 / 3 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3909 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1439) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1440) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1441) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1440) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1440 {s : ℕ} (hs : 3909 ≤ s) :
    epeakE s 1440 < (1 + (8 / 3) * (2 / 3) ^ 1440) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1440

theorem dc_neg_of_ge_m1440 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1440)) / 16 + G / (64 * 3 ^ 1440))
        + epeakE s 1440)
    (hs : 3909 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1440


theorem threshold_m1441 : epeakE 3911 1441 < (1 + (8 / 3) * (2 / 3) ^ 1441) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3911) = (((108 / 125 : ℝ)) ^ 128) ^ 30 * ((108 / 125 : ℝ)) ^ 71 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3911) = (((2 / 3 : ℝ)) ^ 128) ^ 30 * ((2 / 3 : ℝ)) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3911 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1440) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1441) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1442) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1441) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1441 {s : ℕ} (hs : 3911 ≤ s) :
    epeakE s 1441 < (1 + (8 / 3) * (2 / 3) ^ 1441) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1441

theorem dc_neg_of_ge_m1441 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1441)) / 16 + G / (64 * 3 ^ 1441))
        + epeakE s 1441)
    (hs : 3911 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1441


theorem threshold_m1442 : epeakE 3914 1442 < (1 + (8 / 3) * (2 / 3) ^ 1442) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3914) = (((108 / 125 : ℝ)) ^ 128) ^ 30 * ((108 / 125 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3914) = (((2 / 3 : ℝ)) ^ 128) ^ 30 * ((2 / 3 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3914 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1441) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1442) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1443) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1442) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1442 {s : ℕ} (hs : 3914 ≤ s) :
    epeakE s 1442 < (1 + (8 / 3) * (2 / 3) ^ 1442) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1442

theorem dc_neg_of_ge_m1442 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1442)) / 16 + G / (64 * 3 ^ 1442))
        + epeakE s 1442)
    (hs : 3914 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1442


theorem threshold_m1443 : epeakE 3917 1443 < (1 + (8 / 3) * (2 / 3) ^ 1443) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3917) = (((108 / 125 : ℝ)) ^ 128) ^ 30 * ((108 / 125 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3917) = (((2 / 3 : ℝ)) ^ 128) ^ 30 * ((2 / 3 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3917 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1442) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1443) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1444) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1443) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 35 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1443 {s : ℕ} (hs : 3917 ≤ s) :
    epeakE s 1443 < (1 + (8 / 3) * (2 / 3) ^ 1443) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1443

theorem dc_neg_of_ge_m1443 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1443)) / 16 + G / (64 * 3 ^ 1443))
        + epeakE s 1443)
    (hs : 3917 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1443


theorem threshold_m1444 : epeakE 3919 1444 < (1 + (8 / 3) * (2 / 3) ^ 1444) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3919) = (((108 / 125 : ℝ)) ^ 128) ^ 30 * ((108 / 125 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3919) = (((2 / 3 : ℝ)) ^ 128) ^ 30 * ((2 / 3 : ℝ)) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3919 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1443) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1444) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1445) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1444) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1444 {s : ℕ} (hs : 3919 ≤ s) :
    epeakE s 1444 < (1 + (8 / 3) * (2 / 3) ^ 1444) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1444

theorem dc_neg_of_ge_m1444 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1444)) / 16 + G / (64 * 3 ^ 1444))
        + epeakE s 1444)
    (hs : 3919 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1444


theorem threshold_m1445 : epeakE 3922 1445 < (1 + (8 / 3) * (2 / 3) ^ 1445) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3922) = (((108 / 125 : ℝ)) ^ 128) ^ 30 * ((108 / 125 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3922) = (((2 / 3 : ℝ)) ^ 128) ^ 30 * ((2 / 3 : ℝ)) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3922 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1444) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1445) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1446) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1445) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 37 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1445 {s : ℕ} (hs : 3922 ≤ s) :
    epeakE s 1445 < (1 + (8 / 3) * (2 / 3) ^ 1445) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1445

theorem dc_neg_of_ge_m1445 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1445)) / 16 + G / (64 * 3 ^ 1445))
        + epeakE s 1445)
    (hs : 3922 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1445


theorem threshold_m1446 : epeakE 3925 1446 < (1 + (8 / 3) * (2 / 3) ^ 1446) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3925) = (((108 / 125 : ℝ)) ^ 128) ^ 30 * ((108 / 125 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3925) = (((2 / 3 : ℝ)) ^ 128) ^ 30 * ((2 / 3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3925 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1445) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1446) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1447) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1446) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 38 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1446 {s : ℕ} (hs : 3925 ≤ s) :
    epeakE s 1446 < (1 + (8 / 3) * (2 / 3) ^ 1446) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1446

theorem dc_neg_of_ge_m1446 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1446)) / 16 + G / (64 * 3 ^ 1446))
        + epeakE s 1446)
    (hs : 3925 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1446


theorem threshold_m1447 : epeakE 3928 1447 < (1 + (8 / 3) * (2 / 3) ^ 1447) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 3928) = (((108 / 125 : ℝ)) ^ 128) ^ 30 * ((108 / 125 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 3928) = (((2 / 3 : ℝ)) ^ 128) ^ 30 * ((2 / 3 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3928 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1446) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1447) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1448) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1447) = (((2 / 3 : ℝ)) ^ 128) ^ 11 * ((2 / 3 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1447 {s : ℕ} (hs : 3928 ≤ s) :
    epeakE s 1447 < (1 + (8 / 3) * (2 / 3) ^ 1447) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1447

theorem dc_neg_of_ge_m1447 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1447)) / 16 + G / (64 * 3 ^ 1447))
        + epeakE s 1447)
    (hs : 3928 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1447


end CollatzConjecture.EPeakDcThresholdsExt180
