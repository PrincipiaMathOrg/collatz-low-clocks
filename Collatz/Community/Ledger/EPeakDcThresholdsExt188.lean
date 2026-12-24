import Collatz.Community.Ledger.EPeakDcThresholdsExt184

/- [lean-e] dc sign thresholds m=1504..1511 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext185-187 held unlanded at claim time, imports landed Ext184 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt188

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1504 : epeakE 4082 1504 < (1 + (8 / 3) * (2 / 3) ^ 1504) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4082) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4082) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4082 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1503) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1504) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1505) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1504) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1504 {s : ℕ} (hs : 4082 ≤ s) :
    epeakE s 1504 < (1 + (8 / 3) * (2 / 3) ^ 1504) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1504

theorem dc_neg_of_ge_m1504 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1504)) / 16 + G / (64 * 3 ^ 1504))
        + epeakE s 1504)
    (hs : 4082 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1504

theorem threshold_m1505 : epeakE 4085 1505 < (1 + (8 / 3) * (2 / 3) ^ 1505) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4085) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4085) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4085 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1504) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1505) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1506) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1505) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1505 {s : ℕ} (hs : 4085 ≤ s) :
    epeakE s 1505 < (1 + (8 / 3) * (2 / 3) ^ 1505) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1505

theorem dc_neg_of_ge_m1505 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1505)) / 16 + G / (64 * 3 ^ 1505))
        + epeakE s 1505)
    (hs : 4085 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1505

theorem threshold_m1506 : epeakE 4087 1506 < (1 + (8 / 3) * (2 / 3) ^ 1506) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4087) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4087) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4087 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1505) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1506) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1507) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1506) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1506 {s : ℕ} (hs : 4087 ≤ s) :
    epeakE s 1506 < (1 + (8 / 3) * (2 / 3) ^ 1506) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1506

theorem dc_neg_of_ge_m1506 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1506)) / 16 + G / (64 * 3 ^ 1506))
        + epeakE s 1506)
    (hs : 4087 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1506

theorem threshold_m1507 : epeakE 4090 1507 < (1 + (8 / 3) * (2 / 3) ^ 1507) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4090) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4090) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4090 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1506) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1507) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1508) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1507) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1507 {s : ℕ} (hs : 4090 ≤ s) :
    epeakE s 1507 < (1 + (8 / 3) * (2 / 3) ^ 1507) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1507

theorem dc_neg_of_ge_m1507 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1507)) / 16 + G / (64 * 3 ^ 1507))
        + epeakE s 1507)
    (hs : 4090 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1507

theorem threshold_m1508 : epeakE 4093 1508 < (1 + (8 / 3) * (2 / 3) ^ 1508) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4093) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4093) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4093 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1507) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1508) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1509) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1508) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1508 {s : ℕ} (hs : 4093 ≤ s) :
    epeakE s 1508 < (1 + (8 / 3) * (2 / 3) ^ 1508) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1508

theorem dc_neg_of_ge_m1508 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1508)) / 16 + G / (64 * 3 ^ 1508))
        + epeakE s 1508)
    (hs : 4093 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1508

theorem threshold_m1509 : epeakE 4096 1509 < (1 + (8 / 3) * (2 / 3) ^ 1509) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4096) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4096) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4096 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1508) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1509) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1510) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1509) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1509 {s : ℕ} (hs : 4096 ≤ s) :
    epeakE s 1509 < (1 + (8 / 3) * (2 / 3) ^ 1509) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1509

theorem dc_neg_of_ge_m1509 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1509)) / 16 + G / (64 * 3 ^ 1509))
        + epeakE s 1509)
    (hs : 4096 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1509

theorem threshold_m1510 : epeakE 4098 1510 < (1 + (8 / 3) * (2 / 3) ^ 1510) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4098) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4098) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4098 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1509) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1510) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1511) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1510) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1510 {s : ℕ} (hs : 4098 ≤ s) :
    epeakE s 1510 < (1 + (8 / 3) * (2 / 3) ^ 1510) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1510

theorem dc_neg_of_ge_m1510 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1510)) / 16 + G / (64 * 3 ^ 1510))
        + epeakE s 1510)
    (hs : 4098 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1510

theorem threshold_m1511 : epeakE 4101 1511 < (1 + (8 / 3) * (2 / 3) ^ 1511) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4101) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4101) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4101 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1510) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1511) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1512) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1511) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1511 {s : ℕ} (hs : 4101 ≤ s) :
    epeakE s 1511 < (1 + (8 / 3) * (2 / 3) ^ 1511) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1511

theorem dc_neg_of_ge_m1511 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1511)) / 16 + G / (64 * 3 ^ 1511))
        + epeakE s 1511)
    (hs : 4101 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1511

end CollatzConjecture.EPeakDcThresholdsExt188
