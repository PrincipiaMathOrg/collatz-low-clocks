import Collatz.Community.Ledger.EPeakDcThresholdsExt174

/- [lean-e] dc sign thresholds m=1448..1455 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt181

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1448 : epeakE 3930 1448 < (1 + (8 / 3) * (2 / 3) ^ 1448) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3930) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3930) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3930 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1447) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1448) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1449) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1448) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1448 {s : ℕ} (hs : 3930 ≤ s) :
    epeakE s 1448 < (1 + (8 / 3) * (2 / 3) ^ 1448) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1448

theorem dc_neg_of_ge_m1448 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1448)) / 16 + G / (64 * 3 ^ 1448))
        + epeakE s 1448)
    (hs : 3930 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1448

theorem threshold_m1449 : epeakE 3933 1449 < (1 + (8 / 3) * (2 / 3) ^ 1449) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3933) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3933) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3933 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1448) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1449) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1450) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1449) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1449 {s : ℕ} (hs : 3933 ≤ s) :
    epeakE s 1449 < (1 + (8 / 3) * (2 / 3) ^ 1449) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1449

theorem dc_neg_of_ge_m1449 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1449)) / 16 + G / (64 * 3 ^ 1449))
        + epeakE s 1449)
    (hs : 3933 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1449

theorem threshold_m1450 : epeakE 3936 1450 < (1 + (8 / 3) * (2 / 3) ^ 1450) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3936) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3936) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3936 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1449) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1450) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1451) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1450) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1450 {s : ℕ} (hs : 3936 ≤ s) :
    epeakE s 1450 < (1 + (8 / 3) * (2 / 3) ^ 1450) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1450

theorem dc_neg_of_ge_m1450 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1450)) / 16 + G / (64 * 3 ^ 1450))
        + epeakE s 1450)
    (hs : 3936 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1450

theorem threshold_m1451 : epeakE 3938 1451 < (1 + (8 / 3) * (2 / 3) ^ 1451) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3938) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3938) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3938 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1450) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1451) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1452) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1451) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1451 {s : ℕ} (hs : 3938 ≤ s) :
    epeakE s 1451 < (1 + (8 / 3) * (2 / 3) ^ 1451) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1451

theorem dc_neg_of_ge_m1451 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1451)) / 16 + G / (64 * 3 ^ 1451))
        + epeakE s 1451)
    (hs : 3938 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1451

theorem threshold_m1452 : epeakE 3941 1452 < (1 + (8 / 3) * (2 / 3) ^ 1452) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3941) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3941) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3941 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1451) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1452) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1453) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1452) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1452 {s : ℕ} (hs : 3941 ≤ s) :
    epeakE s 1452 < (1 + (8 / 3) * (2 / 3) ^ 1452) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1452

theorem dc_neg_of_ge_m1452 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1452)) / 16 + G / (64 * 3 ^ 1452))
        + epeakE s 1452)
    (hs : 3941 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1452

theorem threshold_m1453 : epeakE 3944 1453 < (1 + (8 / 3) * (2 / 3) ^ 1453) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3944) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3944) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3944 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1452) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1453) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1454) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1453) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1453 {s : ℕ} (hs : 3944 ≤ s) :
    epeakE s 1453 < (1 + (8 / 3) * (2 / 3) ^ 1453) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1453

theorem dc_neg_of_ge_m1453 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1453)) / 16 + G / (64 * 3 ^ 1453))
        + epeakE s 1453)
    (hs : 3944 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1453

theorem threshold_m1454 : epeakE 3947 1454 < (1 + (8 / 3) * (2 / 3) ^ 1454) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3947) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3947) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3947 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1453) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1454) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1455) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1454) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1454 {s : ℕ} (hs : 3947 ≤ s) :
    epeakE s 1454 < (1 + (8 / 3) * (2 / 3) ^ 1454) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1454

theorem dc_neg_of_ge_m1454 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1454)) / 16 + G / (64 * 3 ^ 1454))
        + epeakE s 1454)
    (hs : 3947 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1454

theorem threshold_m1455 : epeakE 3949 1455 < (1 + (8 / 3) * (2 / 3) ^ 1455) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3949) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3949) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3949 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1454) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1455) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1456) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1455) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1455 {s : ℕ} (hs : 3949 ≤ s) :
    epeakE s 1455 < (1 + (8 / 3) * (2 / 3) ^ 1455) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1455

theorem dc_neg_of_ge_m1455 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1455)) / 16 + G / (64 * 3 ^ 1455))
        + epeakE s 1455)
    (hs : 3949 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1455

end CollatzConjecture.EPeakDcThresholdsExt181
