import Collatz.Community.Ledger.EPeakDcThresholdsExt181

/- [lean-e] dc sign thresholds m=1552..1559 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt194

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1552 : epeakE 4212 1552 < (1 + (8 / 3) * (2 / 3) ^ 1552) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4212) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4212) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4212 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1551) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1552) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1553) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1552) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1552 {s : ℕ} (hs : 4212 ≤ s) :
    epeakE s 1552 < (1 + (8 / 3) * (2 / 3) ^ 1552) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1552

theorem dc_neg_of_ge_m1552 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1552)) / 16 + G / (64 * 3 ^ 1552))
        + epeakE s 1552)
    (hs : 4212 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1552

theorem threshold_m1553 : epeakE 4215 1553 < (1 + (8 / 3) * (2 / 3) ^ 1553) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4215) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4215) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4215 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1552) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1553) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1554) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1553) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1553 {s : ℕ} (hs : 4215 ≤ s) :
    epeakE s 1553 < (1 + (8 / 3) * (2 / 3) ^ 1553) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1553

theorem dc_neg_of_ge_m1553 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1553)) / 16 + G / (64 * 3 ^ 1553))
        + epeakE s 1553)
    (hs : 4215 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1553

theorem threshold_m1554 : epeakE 4217 1554 < (1 + (8 / 3) * (2 / 3) ^ 1554) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4217) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4217) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4217 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1553) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1554) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1555) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1554) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1554 {s : ℕ} (hs : 4217 ≤ s) :
    epeakE s 1554 < (1 + (8 / 3) * (2 / 3) ^ 1554) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1554

theorem dc_neg_of_ge_m1554 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1554)) / 16 + G / (64 * 3 ^ 1554))
        + epeakE s 1554)
    (hs : 4217 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1554

theorem threshold_m1555 : epeakE 4220 1555 < (1 + (8 / 3) * (2 / 3) ^ 1555) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4220) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4220) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4220 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1554) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1555) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1556) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1555) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1555 {s : ℕ} (hs : 4220 ≤ s) :
    epeakE s 1555 < (1 + (8 / 3) * (2 / 3) ^ 1555) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1555

theorem dc_neg_of_ge_m1555 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1555)) / 16 + G / (64 * 3 ^ 1555))
        + epeakE s 1555)
    (hs : 4220 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1555

theorem threshold_m1556 : epeakE 4223 1556 < (1 + (8 / 3) * (2 / 3) ^ 1556) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4223) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4223) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4223 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1555) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1556) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1557) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1556) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1556 {s : ℕ} (hs : 4223 ≤ s) :
    epeakE s 1556 < (1 + (8 / 3) * (2 / 3) ^ 1556) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1556

theorem dc_neg_of_ge_m1556 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1556)) / 16 + G / (64 * 3 ^ 1556))
        + epeakE s 1556)
    (hs : 4223 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1556

theorem threshold_m1557 : epeakE 4226 1557 < (1 + (8 / 3) * (2 / 3) ^ 1557) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4226) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4226) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4226 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1556) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1557) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1558) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1557) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1557 {s : ℕ} (hs : 4226 ≤ s) :
    epeakE s 1557 < (1 + (8 / 3) * (2 / 3) ^ 1557) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1557

theorem dc_neg_of_ge_m1557 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1557)) / 16 + G / (64 * 3 ^ 1557))
        + epeakE s 1557)
    (hs : 4226 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1557

theorem threshold_m1558 : epeakE 4228 1558 < (1 + (8 / 3) * (2 / 3) ^ 1558) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4228) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4228) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4228 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1557) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1558) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1559) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1558) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1558 {s : ℕ} (hs : 4228 ≤ s) :
    epeakE s 1558 < (1 + (8 / 3) * (2 / 3) ^ 1558) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1558

theorem dc_neg_of_ge_m1558 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1558)) / 16 + G / (64 * 3 ^ 1558))
        + epeakE s 1558)
    (hs : 4228 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1558

theorem threshold_m1559 : epeakE 4231 1559 < (1 + (8 / 3) * (2 / 3) ^ 1559) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4231) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4231) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4231 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1558) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1559) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1560) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1559) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1559 {s : ℕ} (hs : 4231 ≤ s) :
    epeakE s 1559 < (1 + (8 / 3) * (2 / 3) ^ 1559) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1559

theorem dc_neg_of_ge_m1559 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1559)) / 16 + G / (64 * 3 ^ 1559))
        + epeakE s 1559)
    (hs : 4231 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1559

end CollatzConjecture.EPeakDcThresholdsExt194
