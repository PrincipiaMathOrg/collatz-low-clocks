import Collatz.Community.Ledger.EPeakDcThresholdsExt207

/- [lean-e] dc sign thresholds m=1704..1711 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext208-212 held unlanded at claim time, imports landed Ext207 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt213

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1704 : epeakE 4624 1704 < (1 + (8 / 3) * (2 / 3) ^ 1704) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4624) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4624) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4624 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1703) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1704) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1705) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1704) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1704 {s : ℕ} (hs : 4624 ≤ s) :
    epeakE s 1704 < (1 + (8 / 3) * (2 / 3) ^ 1704) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1704

theorem dc_neg_of_ge_m1704 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1704)) / 16 + G / (64 * 3 ^ 1704))
        + epeakE s 1704)
    (hs : 4624 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1704

theorem threshold_m1705 : epeakE 4627 1705 < (1 + (8 / 3) * (2 / 3) ^ 1705) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4627) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4627) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4627 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1704) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1705) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1706) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1705) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1705 {s : ℕ} (hs : 4627 ≤ s) :
    epeakE s 1705 < (1 + (8 / 3) * (2 / 3) ^ 1705) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1705

theorem dc_neg_of_ge_m1705 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1705)) / 16 + G / (64 * 3 ^ 1705))
        + epeakE s 1705)
    (hs : 4627 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1705

theorem threshold_m1706 : epeakE 4629 1706 < (1 + (8 / 3) * (2 / 3) ^ 1706) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4629) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4629) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4629 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1705) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1706) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1707) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1706) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1706 {s : ℕ} (hs : 4629 ≤ s) :
    epeakE s 1706 < (1 + (8 / 3) * (2 / 3) ^ 1706) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1706

theorem dc_neg_of_ge_m1706 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1706)) / 16 + G / (64 * 3 ^ 1706))
        + epeakE s 1706)
    (hs : 4629 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1706

theorem threshold_m1707 : epeakE 4632 1707 < (1 + (8 / 3) * (2 / 3) ^ 1707) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4632) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4632) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4632 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1706) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1707) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1708) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1707) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1707 {s : ℕ} (hs : 4632 ≤ s) :
    epeakE s 1707 < (1 + (8 / 3) * (2 / 3) ^ 1707) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1707

theorem dc_neg_of_ge_m1707 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1707)) / 16 + G / (64 * 3 ^ 1707))
        + epeakE s 1707)
    (hs : 4632 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1707

theorem threshold_m1708 : epeakE 4635 1708 < (1 + (8 / 3) * (2 / 3) ^ 1708) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4635) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4635) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4635 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1707) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1708) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1709) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1708) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1708 {s : ℕ} (hs : 4635 ≤ s) :
    epeakE s 1708 < (1 + (8 / 3) * (2 / 3) ^ 1708) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1708

theorem dc_neg_of_ge_m1708 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1708)) / 16 + G / (64 * 3 ^ 1708))
        + epeakE s 1708)
    (hs : 4635 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1708

theorem threshold_m1709 : epeakE 4637 1709 < (1 + (8 / 3) * (2 / 3) ^ 1709) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4637) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4637) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4637 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1708) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1709) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1710) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1709) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1709 {s : ℕ} (hs : 4637 ≤ s) :
    epeakE s 1709 < (1 + (8 / 3) * (2 / 3) ^ 1709) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1709

theorem dc_neg_of_ge_m1709 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1709)) / 16 + G / (64 * 3 ^ 1709))
        + epeakE s 1709)
    (hs : 4637 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1709

theorem threshold_m1710 : epeakE 4640 1710 < (1 + (8 / 3) * (2 / 3) ^ 1710) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4640) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4640) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4640 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1709) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1710) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1711) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1710) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1710 {s : ℕ} (hs : 4640 ≤ s) :
    epeakE s 1710 < (1 + (8 / 3) * (2 / 3) ^ 1710) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1710

theorem dc_neg_of_ge_m1710 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1710)) / 16 + G / (64 * 3 ^ 1710))
        + epeakE s 1710)
    (hs : 4640 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1710

theorem threshold_m1711 : epeakE 4643 1711 < (1 + (8 / 3) * (2 / 3) ^ 1711) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4643) = ((108 / 125 : ℝ) ^ 128) ^ 36 * (108 / 125 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4643) = ((2 / 3 : ℝ) ^ 128) ^ 36 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4643 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1710) = ((2 : ℝ) ^ 128) ^ 13 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1711) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1712) = ((3 : ℝ) ^ 128) ^ 13 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1711) = ((2 / 3 : ℝ) ^ 128) ^ 13 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1711 {s : ℕ} (hs : 4643 ≤ s) :
    epeakE s 1711 < (1 + (8 / 3) * (2 / 3) ^ 1711) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1711

theorem dc_neg_of_ge_m1711 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1711)) / 16 + G / (64 * 3 ^ 1711))
        + epeakE s 1711)
    (hs : 4643 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1711

end CollatzConjecture.EPeakDcThresholdsExt213
