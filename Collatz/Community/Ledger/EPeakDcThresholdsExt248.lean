import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- [lean-e] dc sign thresholds m=1984..1991 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt248

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1984 : epeakE 5383 1984 < (1 + (8 / 3) * (2 / 3) ^ 1984) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5383) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5383) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5383 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1983) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1984) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1985) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1984) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1984 {s : ℕ} (hs : 5383 ≤ s) :
    epeakE s 1984 < (1 + (8 / 3) * (2 / 3) ^ 1984) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1984

theorem dc_neg_of_ge_m1984 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1984)) / 16 + G / (64 * 3 ^ 1984))
        + epeakE s 1984)
    (hs : 5383 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1984

theorem threshold_m1985 : epeakE 5385 1985 < (1 + (8 / 3) * (2 / 3) ^ 1985) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5385) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5385) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5385 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1984) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1985) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1986) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1985) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1985 {s : ℕ} (hs : 5385 ≤ s) :
    epeakE s 1985 < (1 + (8 / 3) * (2 / 3) ^ 1985) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1985

theorem dc_neg_of_ge_m1985 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1985)) / 16 + G / (64 * 3 ^ 1985))
        + epeakE s 1985)
    (hs : 5385 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1985

theorem threshold_m1986 : epeakE 5388 1986 < (1 + (8 / 3) * (2 / 3) ^ 1986) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5388) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5388) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5388 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1985) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1986) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1987) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1986) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1986 {s : ℕ} (hs : 5388 ≤ s) :
    epeakE s 1986 < (1 + (8 / 3) * (2 / 3) ^ 1986) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1986

theorem dc_neg_of_ge_m1986 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1986)) / 16 + G / (64 * 3 ^ 1986))
        + epeakE s 1986)
    (hs : 5388 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1986

theorem threshold_m1987 : epeakE 5391 1987 < (1 + (8 / 3) * (2 / 3) ^ 1987) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5391) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5391) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5391 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1986) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1987) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1988) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1987) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1987 {s : ℕ} (hs : 5391 ≤ s) :
    epeakE s 1987 < (1 + (8 / 3) * (2 / 3) ^ 1987) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1987

theorem dc_neg_of_ge_m1987 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1987)) / 16 + G / (64 * 3 ^ 1987))
        + epeakE s 1987)
    (hs : 5391 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1987

theorem threshold_m1988 : epeakE 5393 1988 < (1 + (8 / 3) * (2 / 3) ^ 1988) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5393) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5393) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5393 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1987) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1988) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1989) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1988) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1988 {s : ℕ} (hs : 5393 ≤ s) :
    epeakE s 1988 < (1 + (8 / 3) * (2 / 3) ^ 1988) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1988

theorem dc_neg_of_ge_m1988 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1988)) / 16 + G / (64 * 3 ^ 1988))
        + epeakE s 1988)
    (hs : 5393 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1988

theorem threshold_m1989 : epeakE 5396 1989 < (1 + (8 / 3) * (2 / 3) ^ 1989) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5396) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5396) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5396 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1988) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1989) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1990) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1989) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1989 {s : ℕ} (hs : 5396 ≤ s) :
    epeakE s 1989 < (1 + (8 / 3) * (2 / 3) ^ 1989) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1989

theorem dc_neg_of_ge_m1989 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1989)) / 16 + G / (64 * 3 ^ 1989))
        + epeakE s 1989)
    (hs : 5396 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1989

theorem threshold_m1990 : epeakE 5399 1990 < (1 + (8 / 3) * (2 / 3) ^ 1990) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5399) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5399) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5399 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1989) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1990) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1991) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1990) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1990 {s : ℕ} (hs : 5399 ≤ s) :
    epeakE s 1990 < (1 + (8 / 3) * (2 / 3) ^ 1990) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1990

theorem dc_neg_of_ge_m1990 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1990)) / 16 + G / (64 * 3 ^ 1990))
        + epeakE s 1990)
    (hs : 5399 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1990

theorem threshold_m1991 : epeakE 5402 1991 < (1 + (8 / 3) * (2 / 3) ^ 1991) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5402) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5402) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5402 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1990) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1991) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1992) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1991) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1991 {s : ℕ} (hs : 5402 ≤ s) :
    epeakE s 1991 < (1 + (8 / 3) * (2 / 3) ^ 1991) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1991

theorem dc_neg_of_ge_m1991 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1991)) / 16 + G / (64 * 3 ^ 1991))
        + epeakE s 1991)
    (hs : 5402 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1991

end CollatzConjecture.EPeakDcThresholdsExt248
