import Collatz.Community.Ledger.EPeakDcThresholdsExt182

/- [lean-e] dc sign thresholds m=1536..1543 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt182; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt192

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1536 : epeakE 4169 1536 < (1 + (8 / 3) * (2 / 3) ^ 1536) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4169) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4169) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4169 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1535) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1536) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1537) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1536) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1536 {s : ℕ} (hs : 4169 ≤ s) :
    epeakE s 1536 < (1 + (8 / 3) * (2 / 3) ^ 1536) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1536

theorem dc_neg_of_ge_m1536 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1536)) / 16 + G / (64 * 3 ^ 1536))
        + epeakE s 1536)
    (hs : 4169 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1536

theorem threshold_m1537 : epeakE 4171 1537 < (1 + (8 / 3) * (2 / 3) ^ 1537) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4171) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4171) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4171 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1536) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1537) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1538) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1537) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1537 {s : ℕ} (hs : 4171 ≤ s) :
    epeakE s 1537 < (1 + (8 / 3) * (2 / 3) ^ 1537) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1537

theorem dc_neg_of_ge_m1537 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1537)) / 16 + G / (64 * 3 ^ 1537))
        + epeakE s 1537)
    (hs : 4171 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1537

theorem threshold_m1538 : epeakE 4174 1538 < (1 + (8 / 3) * (2 / 3) ^ 1538) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4174) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4174) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4174 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1537) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1538) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1539) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1538) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1538 {s : ℕ} (hs : 4174 ≤ s) :
    epeakE s 1538 < (1 + (8 / 3) * (2 / 3) ^ 1538) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1538

theorem dc_neg_of_ge_m1538 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1538)) / 16 + G / (64 * 3 ^ 1538))
        + epeakE s 1538)
    (hs : 4174 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1538

theorem threshold_m1539 : epeakE 4177 1539 < (1 + (8 / 3) * (2 / 3) ^ 1539) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4177) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4177) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4177 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1538) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1539) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1540) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1539) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1539 {s : ℕ} (hs : 4177 ≤ s) :
    epeakE s 1539 < (1 + (8 / 3) * (2 / 3) ^ 1539) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1539

theorem dc_neg_of_ge_m1539 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1539)) / 16 + G / (64 * 3 ^ 1539))
        + epeakE s 1539)
    (hs : 4177 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1539

theorem threshold_m1540 : epeakE 4180 1540 < (1 + (8 / 3) * (2 / 3) ^ 1540) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4180) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4180) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4180 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1539) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1540) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1541) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1540) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1540 {s : ℕ} (hs : 4180 ≤ s) :
    epeakE s 1540 < (1 + (8 / 3) * (2 / 3) ^ 1540) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1540

theorem dc_neg_of_ge_m1540 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1540)) / 16 + G / (64 * 3 ^ 1540))
        + epeakE s 1540)
    (hs : 4180 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1540

theorem threshold_m1541 : epeakE 4182 1541 < (1 + (8 / 3) * (2 / 3) ^ 1541) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4182) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4182) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4182 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1540) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1541) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1542) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1541) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1541 {s : ℕ} (hs : 4182 ≤ s) :
    epeakE s 1541 < (1 + (8 / 3) * (2 / 3) ^ 1541) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1541

theorem dc_neg_of_ge_m1541 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1541)) / 16 + G / (64 * 3 ^ 1541))
        + epeakE s 1541)
    (hs : 4182 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1541

theorem threshold_m1542 : epeakE 4185 1542 < (1 + (8 / 3) * (2 / 3) ^ 1542) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4185) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4185) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4185 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1541) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1542) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1543) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1542) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1542 {s : ℕ} (hs : 4185 ≤ s) :
    epeakE s 1542 < (1 + (8 / 3) * (2 / 3) ^ 1542) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1542

theorem dc_neg_of_ge_m1542 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1542)) / 16 + G / (64 * 3 ^ 1542))
        + epeakE s 1542)
    (hs : 4185 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1542

theorem threshold_m1543 : epeakE 4188 1543 < (1 + (8 / 3) * (2 / 3) ^ 1543) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4188) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4188) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4188 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1542) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1543) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1544) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1543) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1543 {s : ℕ} (hs : 4188 ≤ s) :
    epeakE s 1543 < (1 + (8 / 3) * (2 / 3) ^ 1543) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1543

theorem dc_neg_of_ge_m1543 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1543)) / 16 + G / (64 * 3 ^ 1543))
        + epeakE s 1543)
    (hs : 4188 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1543

end CollatzConjecture.EPeakDcThresholdsExt192
