import Collatz.Community.Ledger.EPeakDcThresholdsExt193

/- [lean-e] dc sign thresholds m=1616..1623 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt193; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt202

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1616 : epeakE 4385 1616 < (1 + (8 / 3) * (2 / 3) ^ 1616) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4385) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4385) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4385 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1615) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1616) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1617) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1616) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1616 {s : ℕ} (hs : 4385 ≤ s) :
    epeakE s 1616 < (1 + (8 / 3) * (2 / 3) ^ 1616) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1616

theorem dc_neg_of_ge_m1616 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1616)) / 16 + G / (64 * 3 ^ 1616))
        + epeakE s 1616)
    (hs : 4385 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1616

theorem threshold_m1617 : epeakE 4388 1617 < (1 + (8 / 3) * (2 / 3) ^ 1617) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4388) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4388) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4388 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1616) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1617) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1618) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1617) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1617 {s : ℕ} (hs : 4388 ≤ s) :
    epeakE s 1617 < (1 + (8 / 3) * (2 / 3) ^ 1617) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1617

theorem dc_neg_of_ge_m1617 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1617)) / 16 + G / (64 * 3 ^ 1617))
        + epeakE s 1617)
    (hs : 4388 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1617

theorem threshold_m1618 : epeakE 4391 1618 < (1 + (8 / 3) * (2 / 3) ^ 1618) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4391) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4391) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4391 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1617) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1618) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1619) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1618) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1618 {s : ℕ} (hs : 4391 ≤ s) :
    epeakE s 1618 < (1 + (8 / 3) * (2 / 3) ^ 1618) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1618

theorem dc_neg_of_ge_m1618 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1618)) / 16 + G / (64 * 3 ^ 1618))
        + epeakE s 1618)
    (hs : 4391 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1618

theorem threshold_m1619 : epeakE 4394 1619 < (1 + (8 / 3) * (2 / 3) ^ 1619) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4394) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4394) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4394 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1618) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1619) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1620) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1619) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1619 {s : ℕ} (hs : 4394 ≤ s) :
    epeakE s 1619 < (1 + (8 / 3) * (2 / 3) ^ 1619) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1619

theorem dc_neg_of_ge_m1619 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1619)) / 16 + G / (64 * 3 ^ 1619))
        + epeakE s 1619)
    (hs : 4394 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1619

theorem threshold_m1620 : epeakE 4396 1620 < (1 + (8 / 3) * (2 / 3) ^ 1620) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4396) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4396) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4396 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1619) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1620) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1621) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1620) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1620 {s : ℕ} (hs : 4396 ≤ s) :
    epeakE s 1620 < (1 + (8 / 3) * (2 / 3) ^ 1620) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1620

theorem dc_neg_of_ge_m1620 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1620)) / 16 + G / (64 * 3 ^ 1620))
        + epeakE s 1620)
    (hs : 4396 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1620

theorem threshold_m1621 : epeakE 4399 1621 < (1 + (8 / 3) * (2 / 3) ^ 1621) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4399) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4399) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4399 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1620) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1621) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1622) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1621) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1621 {s : ℕ} (hs : 4399 ≤ s) :
    epeakE s 1621 < (1 + (8 / 3) * (2 / 3) ^ 1621) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1621

theorem dc_neg_of_ge_m1621 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1621)) / 16 + G / (64 * 3 ^ 1621))
        + epeakE s 1621)
    (hs : 4399 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1621

theorem threshold_m1622 : epeakE 4402 1622 < (1 + (8 / 3) * (2 / 3) ^ 1622) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4402) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4402) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4402 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1621) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1622) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1623) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1622) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1622 {s : ℕ} (hs : 4402 ≤ s) :
    epeakE s 1622 < (1 + (8 / 3) * (2 / 3) ^ 1622) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1622

theorem dc_neg_of_ge_m1622 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1622)) / 16 + G / (64 * 3 ^ 1622))
        + epeakE s 1622)
    (hs : 4402 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1622

theorem threshold_m1623 : epeakE 4404 1623 < (1 + (8 / 3) * (2 / 3) ^ 1623) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4404) = ((108 / 125 : ℝ) ^ 128) ^ 34 * (108 / 125 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4404) = ((2 / 3 : ℝ) ^ 128) ^ 34 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4404 + 2)) = ((2 : ℝ) ^ 128) ^ 34 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1622) = ((2 : ℝ) ^ 128) ^ 12 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1623) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1624) = ((3 : ℝ) ^ 128) ^ 12 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1623) = ((2 / 3 : ℝ) ^ 128) ^ 12 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1623 {s : ℕ} (hs : 4404 ≤ s) :
    epeakE s 1623 < (1 + (8 / 3) * (2 / 3) ^ 1623) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1623

theorem dc_neg_of_ge_m1623 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1623)) / 16 + G / (64 * 3 ^ 1623))
        + epeakE s 1623)
    (hs : 4404 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1623

end CollatzConjecture.EPeakDcThresholdsExt202
