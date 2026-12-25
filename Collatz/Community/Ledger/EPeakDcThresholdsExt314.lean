import Collatz.Community.Ledger.EPeakDcThresholdsExt152
/- [lean-e] dc sign thresholds m=2512..2519 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext152
(precedent Ext64 importing Ext62; statements unchanged); proof uses
only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt314

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2512 : epeakE 6813 2512 < (1 + (8 / 3) * (2 / 3) ^ 2512) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6813) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6813) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6813 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2511) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2512) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2513) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2512) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2512 {s : ℕ} (hs : 6813 ≤ s) :
    epeakE s 2512 < (1 + (8 / 3) * (2 / 3) ^ 2512) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2512

theorem dc_neg_of_ge_m2512 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2512)) / 16 + G / (64 * 3 ^ 2512))
        + epeakE s 2512)
    (hs : 6813 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2512

theorem threshold_m2513 : epeakE 6816 2513 < (1 + (8 / 3) * (2 / 3) ^ 2513) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6816) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6816) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6816 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2512) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2513) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2514) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2513) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2513 {s : ℕ} (hs : 6816 ≤ s) :
    epeakE s 2513 < (1 + (8 / 3) * (2 / 3) ^ 2513) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2513

theorem dc_neg_of_ge_m2513 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2513)) / 16 + G / (64 * 3 ^ 2513))
        + epeakE s 2513)
    (hs : 6816 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2513

theorem threshold_m2514 : epeakE 6819 2514 < (1 + (8 / 3) * (2 / 3) ^ 2514) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6819) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6819) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6819 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2513) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2514) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2515) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2514) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2514 {s : ℕ} (hs : 6819 ≤ s) :
    epeakE s 2514 < (1 + (8 / 3) * (2 / 3) ^ 2514) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2514

theorem dc_neg_of_ge_m2514 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2514)) / 16 + G / (64 * 3 ^ 2514))
        + epeakE s 2514)
    (hs : 6819 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2514

theorem threshold_m2515 : epeakE 6821 2515 < (1 + (8 / 3) * (2 / 3) ^ 2515) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6821) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6821) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6821 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2514) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2515) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2516) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2515) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2515 {s : ℕ} (hs : 6821 ≤ s) :
    epeakE s 2515 < (1 + (8 / 3) * (2 / 3) ^ 2515) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2515

theorem dc_neg_of_ge_m2515 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2515)) / 16 + G / (64 * 3 ^ 2515))
        + epeakE s 2515)
    (hs : 6821 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2515

theorem threshold_m2516 : epeakE 6824 2516 < (1 + (8 / 3) * (2 / 3) ^ 2516) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6824) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6824) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6824 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2515) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2516) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2517) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2516) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2516 {s : ℕ} (hs : 6824 ≤ s) :
    epeakE s 2516 < (1 + (8 / 3) * (2 / 3) ^ 2516) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2516

theorem dc_neg_of_ge_m2516 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2516)) / 16 + G / (64 * 3 ^ 2516))
        + epeakE s 2516)
    (hs : 6824 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2516

theorem threshold_m2517 : epeakE 6827 2517 < (1 + (8 / 3) * (2 / 3) ^ 2517) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6827) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6827) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6827 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2516) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2517) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2518) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2517) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2517 {s : ℕ} (hs : 6827 ≤ s) :
    epeakE s 2517 < (1 + (8 / 3) * (2 / 3) ^ 2517) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2517

theorem dc_neg_of_ge_m2517 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2517)) / 16 + G / (64 * 3 ^ 2517))
        + epeakE s 2517)
    (hs : 6827 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2517

theorem threshold_m2518 : epeakE 6829 2518 < (1 + (8 / 3) * (2 / 3) ^ 2518) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6829) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6829) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6829 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2517) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2518) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2519) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2518) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2518 {s : ℕ} (hs : 6829 ≤ s) :
    epeakE s 2518 < (1 + (8 / 3) * (2 / 3) ^ 2518) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2518

theorem dc_neg_of_ge_m2518 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2518)) / 16 + G / (64 * 3 ^ 2518))
        + epeakE s 2518)
    (hs : 6829 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2518

theorem threshold_m2519 : epeakE 6832 2519 < (1 + (8 / 3) * (2 / 3) ^ 2519) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6832) = ((108 / 125 : ℝ) ^ 128) ^ 53 * (108 / 125 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6832) = ((2 / 3 : ℝ) ^ 128) ^ 53 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6832 + 2)) = ((2 : ℝ) ^ 128) ^ 53 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2518) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2519) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2520) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2519) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2519 {s : ℕ} (hs : 6832 ≤ s) :
    epeakE s 2519 < (1 + (8 / 3) * (2 / 3) ^ 2519) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2519

theorem dc_neg_of_ge_m2519 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2519)) / 16 + G / (64 * 3 ^ 2519))
        + epeakE s 2519)
    (hs : 6832 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2519

end CollatzConjecture.EPeakDcThresholdsExt314
