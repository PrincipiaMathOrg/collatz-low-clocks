import Collatz.Community.Ledger.EPeakDcThresholdsExt187

/- [lean-e] dc sign thresholds m=1592..1599 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt187; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt199

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1592 : epeakE 4320 1592 < (1 + (8 / 3) * (2 / 3) ^ 1592) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4320) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4320) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4320 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1591) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1592) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1593) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1592) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1592 {s : ℕ} (hs : 4320 ≤ s) :
    epeakE s 1592 < (1 + (8 / 3) * (2 / 3) ^ 1592) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1592

theorem dc_neg_of_ge_m1592 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1592)) / 16 + G / (64 * 3 ^ 1592))
        + epeakE s 1592)
    (hs : 4320 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1592

theorem threshold_m1593 : epeakE 4323 1593 < (1 + (8 / 3) * (2 / 3) ^ 1593) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4323) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4323) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4323 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1592) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1593) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1594) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1593) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1593 {s : ℕ} (hs : 4323 ≤ s) :
    epeakE s 1593 < (1 + (8 / 3) * (2 / 3) ^ 1593) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1593

theorem dc_neg_of_ge_m1593 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1593)) / 16 + G / (64 * 3 ^ 1593))
        + epeakE s 1593)
    (hs : 4323 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1593

theorem threshold_m1594 : epeakE 4326 1594 < (1 + (8 / 3) * (2 / 3) ^ 1594) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4326) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4326) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4326 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1593) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1594) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1595) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1594) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1594 {s : ℕ} (hs : 4326 ≤ s) :
    epeakE s 1594 < (1 + (8 / 3) * (2 / 3) ^ 1594) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1594

theorem dc_neg_of_ge_m1594 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1594)) / 16 + G / (64 * 3 ^ 1594))
        + epeakE s 1594)
    (hs : 4326 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1594

theorem threshold_m1595 : epeakE 4329 1595 < (1 + (8 / 3) * (2 / 3) ^ 1595) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4329) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4329) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4329 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1594) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1595) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1596) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1595) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1595 {s : ℕ} (hs : 4329 ≤ s) :
    epeakE s 1595 < (1 + (8 / 3) * (2 / 3) ^ 1595) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1595

theorem dc_neg_of_ge_m1595 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1595)) / 16 + G / (64 * 3 ^ 1595))
        + epeakE s 1595)
    (hs : 4329 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1595

theorem threshold_m1596 : epeakE 4331 1596 < (1 + (8 / 3) * (2 / 3) ^ 1596) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4331) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4331) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4331 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1595) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1596) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1597) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1596) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1596 {s : ℕ} (hs : 4331 ≤ s) :
    epeakE s 1596 < (1 + (8 / 3) * (2 / 3) ^ 1596) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1596

theorem dc_neg_of_ge_m1596 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1596)) / 16 + G / (64 * 3 ^ 1596))
        + epeakE s 1596)
    (hs : 4331 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1596

theorem threshold_m1597 : epeakE 4334 1597 < (1 + (8 / 3) * (2 / 3) ^ 1597) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4334) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4334) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4334 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1596) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1597) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1598) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1597) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1597 {s : ℕ} (hs : 4334 ≤ s) :
    epeakE s 1597 < (1 + (8 / 3) * (2 / 3) ^ 1597) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1597

theorem dc_neg_of_ge_m1597 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1597)) / 16 + G / (64 * 3 ^ 1597))
        + epeakE s 1597)
    (hs : 4334 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1597

theorem threshold_m1598 : epeakE 4337 1598 < (1 + (8 / 3) * (2 / 3) ^ 1598) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4337) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4337) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4337 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1597) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1598) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1599) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1598) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1598 {s : ℕ} (hs : 4337 ≤ s) :
    epeakE s 1598 < (1 + (8 / 3) * (2 / 3) ^ 1598) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1598

theorem dc_neg_of_ge_m1598 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1598)) / 16 + G / (64 * 3 ^ 1598))
        + epeakE s 1598)
    (hs : 4337 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1598

theorem threshold_m1599 : epeakE 4339 1599 < (1 + (8 / 3) * (2 / 3) ^ 1599) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4339) = ((108 / 125 : ℝ) ^ 128) ^ 33 * (108 / 125 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4339) = ((2 / 3 : ℝ) ^ 128) ^ 33 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4339 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1598) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1599) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1600) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1599) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1599 {s : ℕ} (hs : 4339 ≤ s) :
    epeakE s 1599 < (1 + (8 / 3) * (2 / 3) ^ 1599) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1599

theorem dc_neg_of_ge_m1599 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1599)) / 16 + G / (64 * 3 ^ 1599))
        + epeakE s 1599)
    (hs : 4339 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1599

end CollatzConjecture.EPeakDcThresholdsExt199
