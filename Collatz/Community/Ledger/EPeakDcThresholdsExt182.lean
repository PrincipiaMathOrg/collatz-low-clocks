import Collatz.Community.Ledger.EPeakDcThresholdsExt175

/- [lean-e] dc sign thresholds m=1456..1463 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt175; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt182

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1456 : epeakE 3952 1456 < (1 + (8 / 3) * (2 / 3) ^ 1456) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3952) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3952) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3952 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1455) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1456) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1457) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1456) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1456 {s : ℕ} (hs : 3952 ≤ s) :
    epeakE s 1456 < (1 + (8 / 3) * (2 / 3) ^ 1456) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1456

theorem dc_neg_of_ge_m1456 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1456)) / 16 + G / (64 * 3 ^ 1456))
        + epeakE s 1456)
    (hs : 3952 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1456

theorem threshold_m1457 : epeakE 3955 1457 < (1 + (8 / 3) * (2 / 3) ^ 1457) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3955) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3955) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3955 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1456) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1457) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1458) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1457) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1457 {s : ℕ} (hs : 3955 ≤ s) :
    epeakE s 1457 < (1 + (8 / 3) * (2 / 3) ^ 1457) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1457

theorem dc_neg_of_ge_m1457 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1457)) / 16 + G / (64 * 3 ^ 1457))
        + epeakE s 1457)
    (hs : 3955 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1457

theorem threshold_m1458 : epeakE 3957 1458 < (1 + (8 / 3) * (2 / 3) ^ 1458) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3957) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3957) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3957 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1457) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1458) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1459) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1458) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1458 {s : ℕ} (hs : 3957 ≤ s) :
    epeakE s 1458 < (1 + (8 / 3) * (2 / 3) ^ 1458) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1458

theorem dc_neg_of_ge_m1458 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1458)) / 16 + G / (64 * 3 ^ 1458))
        + epeakE s 1458)
    (hs : 3957 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1458

theorem threshold_m1459 : epeakE 3960 1459 < (1 + (8 / 3) * (2 / 3) ^ 1459) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3960) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3960) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3960 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1458) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1459) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1460) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1459) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1459 {s : ℕ} (hs : 3960 ≤ s) :
    epeakE s 1459 < (1 + (8 / 3) * (2 / 3) ^ 1459) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1459

theorem dc_neg_of_ge_m1459 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1459)) / 16 + G / (64 * 3 ^ 1459))
        + epeakE s 1459)
    (hs : 3960 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1459

theorem threshold_m1460 : epeakE 3963 1460 < (1 + (8 / 3) * (2 / 3) ^ 1460) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3963) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3963) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3963 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1459) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1460) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1461) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1460) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1460 {s : ℕ} (hs : 3963 ≤ s) :
    epeakE s 1460 < (1 + (8 / 3) * (2 / 3) ^ 1460) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1460

theorem dc_neg_of_ge_m1460 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1460)) / 16 + G / (64 * 3 ^ 1460))
        + epeakE s 1460)
    (hs : 3963 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1460

theorem threshold_m1461 : epeakE 3965 1461 < (1 + (8 / 3) * (2 / 3) ^ 1461) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3965) = ((108 / 125 : ℝ) ^ 128) ^ 30 * (108 / 125 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3965) = ((2 / 3 : ℝ) ^ 128) ^ 30 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3965 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1460) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1461) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1462) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1461) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1461 {s : ℕ} (hs : 3965 ≤ s) :
    epeakE s 1461 < (1 + (8 / 3) * (2 / 3) ^ 1461) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1461

theorem dc_neg_of_ge_m1461 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1461)) / 16 + G / (64 * 3 ^ 1461))
        + epeakE s 1461)
    (hs : 3965 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1461

theorem threshold_m1462 : epeakE 3968 1462 < (1 + (8 / 3) * (2 / 3) ^ 1462) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3968) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3968) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3968 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1461) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1462) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1463) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1462) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1462 {s : ℕ} (hs : 3968 ≤ s) :
    epeakE s 1462 < (1 + (8 / 3) * (2 / 3) ^ 1462) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1462

theorem dc_neg_of_ge_m1462 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1462)) / 16 + G / (64 * 3 ^ 1462))
        + epeakE s 1462)
    (hs : 3968 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1462

theorem threshold_m1463 : epeakE 3971 1463 < (1 + (8 / 3) * (2 / 3) ^ 1463) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3971) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3971) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3971 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1462) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1463) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1464) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1463) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1463 {s : ℕ} (hs : 3971 ≤ s) :
    epeakE s 1463 < (1 + (8 / 3) * (2 / 3) ^ 1463) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1463

theorem dc_neg_of_ge_m1463 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1463)) / 16 + G / (64 * 3 ^ 1463))
        + epeakE s 1463)
    (hs : 3971 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1463

end CollatzConjecture.EPeakDcThresholdsExt182
