import Collatz.Community.Ledger.EPeakDcThresholdsExt176

/- [lean-e] dc sign thresholds m=1496..1503 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt176; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt187

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1496 : epeakE 4060 1496 < (1 + (8 / 3) * (2 / 3) ^ 1496) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4060) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4060) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4060 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1495) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1496) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1497) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1496) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1496 {s : ℕ} (hs : 4060 ≤ s) :
    epeakE s 1496 < (1 + (8 / 3) * (2 / 3) ^ 1496) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1496

theorem dc_neg_of_ge_m1496 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1496)) / 16 + G / (64 * 3 ^ 1496))
        + epeakE s 1496)
    (hs : 4060 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1496

theorem threshold_m1497 : epeakE 4063 1497 < (1 + (8 / 3) * (2 / 3) ^ 1497) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4063) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4063) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4063 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1496) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1497) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1498) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1497) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1497 {s : ℕ} (hs : 4063 ≤ s) :
    epeakE s 1497 < (1 + (8 / 3) * (2 / 3) ^ 1497) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1497

theorem dc_neg_of_ge_m1497 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1497)) / 16 + G / (64 * 3 ^ 1497))
        + epeakE s 1497)
    (hs : 4063 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1497

theorem threshold_m1498 : epeakE 4066 1498 < (1 + (8 / 3) * (2 / 3) ^ 1498) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4066) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4066) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4066 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1497) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1498) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1499) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1498) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1498 {s : ℕ} (hs : 4066 ≤ s) :
    epeakE s 1498 < (1 + (8 / 3) * (2 / 3) ^ 1498) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1498

theorem dc_neg_of_ge_m1498 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1498)) / 16 + G / (64 * 3 ^ 1498))
        + epeakE s 1498)
    (hs : 4066 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1498

theorem threshold_m1499 : epeakE 4068 1499 < (1 + (8 / 3) * (2 / 3) ^ 1499) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4068) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4068) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4068 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1498) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1499) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1500) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1499) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1499 {s : ℕ} (hs : 4068 ≤ s) :
    epeakE s 1499 < (1 + (8 / 3) * (2 / 3) ^ 1499) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1499

theorem dc_neg_of_ge_m1499 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1499)) / 16 + G / (64 * 3 ^ 1499))
        + epeakE s 1499)
    (hs : 4068 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1499

theorem threshold_m1500 : epeakE 4071 1500 < (1 + (8 / 3) * (2 / 3) ^ 1500) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4071) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4071) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4071 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1499) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1500) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1501) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1500) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1500 {s : ℕ} (hs : 4071 ≤ s) :
    epeakE s 1500 < (1 + (8 / 3) * (2 / 3) ^ 1500) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1500

theorem dc_neg_of_ge_m1500 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1500)) / 16 + G / (64 * 3 ^ 1500))
        + epeakE s 1500)
    (hs : 4071 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1500

theorem threshold_m1501 : epeakE 4074 1501 < (1 + (8 / 3) * (2 / 3) ^ 1501) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4074) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4074) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4074 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1500) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1501) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1502) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1501) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1501 {s : ℕ} (hs : 4074 ≤ s) :
    epeakE s 1501 < (1 + (8 / 3) * (2 / 3) ^ 1501) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1501

theorem dc_neg_of_ge_m1501 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1501)) / 16 + G / (64 * 3 ^ 1501))
        + epeakE s 1501)
    (hs : 4074 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1501

theorem threshold_m1502 : epeakE 4077 1502 < (1 + (8 / 3) * (2 / 3) ^ 1502) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4077) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4077) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4077 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1501) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1502) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1503) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1502) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1502 {s : ℕ} (hs : 4077 ≤ s) :
    epeakE s 1502 < (1 + (8 / 3) * (2 / 3) ^ 1502) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1502

theorem dc_neg_of_ge_m1502 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1502)) / 16 + G / (64 * 3 ^ 1502))
        + epeakE s 1502)
    (hs : 4077 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1502

theorem threshold_m1503 : epeakE 4079 1503 < (1 + (8 / 3) * (2 / 3) ^ 1503) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4079) = ((108 / 125 : ℝ) ^ 128) ^ 31 * (108 / 125 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4079) = ((2 / 3 : ℝ) ^ 128) ^ 31 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4079 + 2)) = ((2 : ℝ) ^ 128) ^ 31 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1502) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1503) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1504) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1503) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1503 {s : ℕ} (hs : 4079 ≤ s) :
    epeakE s 1503 < (1 + (8 / 3) * (2 / 3) ^ 1503) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1503

theorem dc_neg_of_ge_m1503 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1503)) / 16 + G / (64 * 3 ^ 1503))
        + epeakE s 1503)
    (hs : 4079 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1503

end CollatzConjecture.EPeakDcThresholdsExt187
