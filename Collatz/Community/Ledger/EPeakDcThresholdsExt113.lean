import Collatz.Community.Ledger.EPeakDcThresholdsExt110

/- [lean-e] dc sign thresholds m=904..911 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext111/112 unlanded at claim time, imports landed Ext110 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt113

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m904 : epeakE 2456 904 < (1 + (8 / 3) * (2 / 3) ^ 904) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2456) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2456) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2456 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 903) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 904) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 905) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 904) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m904 {s : ℕ} (hs : 2456 ≤ s) :
    epeakE s 904 < (1 + (8 / 3) * (2 / 3) ^ 904) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m904

theorem dc_neg_of_ge_m904 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 904)) / 16 + G / (64 * 3 ^ 904))
        + epeakE s 904)
    (hs : 2456 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m904

theorem threshold_m905 : epeakE 2459 905 < (1 + (8 / 3) * (2 / 3) ^ 905) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2459) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2459) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2459 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 904) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 905) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 906) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 905) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m905 {s : ℕ} (hs : 2459 ≤ s) :
    epeakE s 905 < (1 + (8 / 3) * (2 / 3) ^ 905) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m905

theorem dc_neg_of_ge_m905 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 905)) / 16 + G / (64 * 3 ^ 905))
        + epeakE s 905)
    (hs : 2459 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m905

theorem threshold_m906 : epeakE 2462 906 < (1 + (8 / 3) * (2 / 3) ^ 906) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2462) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2462) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2462 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 905) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 906) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 907) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 906) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m906 {s : ℕ} (hs : 2462 ≤ s) :
    epeakE s 906 < (1 + (8 / 3) * (2 / 3) ^ 906) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m906

theorem dc_neg_of_ge_m906 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 906)) / 16 + G / (64 * 3 ^ 906))
        + epeakE s 906)
    (hs : 2462 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m906

theorem threshold_m907 : epeakE 2464 907 < (1 + (8 / 3) * (2 / 3) ^ 907) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2464) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2464) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2464 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 906) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 907) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 908) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 907) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m907 {s : ℕ} (hs : 2464 ≤ s) :
    epeakE s 907 < (1 + (8 / 3) * (2 / 3) ^ 907) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m907

theorem dc_neg_of_ge_m907 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 907)) / 16 + G / (64 * 3 ^ 907))
        + epeakE s 907)
    (hs : 2464 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m907

theorem threshold_m908 : epeakE 2467 908 < (1 + (8 / 3) * (2 / 3) ^ 908) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2467) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2467) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2467 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 907) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 908) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 909) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 908) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m908 {s : ℕ} (hs : 2467 ≤ s) :
    epeakE s 908 < (1 + (8 / 3) * (2 / 3) ^ 908) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m908

theorem dc_neg_of_ge_m908 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 908)) / 16 + G / (64 * 3 ^ 908))
        + epeakE s 908)
    (hs : 2467 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m908

theorem threshold_m909 : epeakE 2470 909 < (1 + (8 / 3) * (2 / 3) ^ 909) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2470) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2470) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2470 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 908) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 909) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 910) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 909) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m909 {s : ℕ} (hs : 2470 ≤ s) :
    epeakE s 909 < (1 + (8 / 3) * (2 / 3) ^ 909) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m909

theorem dc_neg_of_ge_m909 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 909)) / 16 + G / (64 * 3 ^ 909))
        + epeakE s 909)
    (hs : 2470 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m909

theorem threshold_m910 : epeakE 2473 910 < (1 + (8 / 3) * (2 / 3) ^ 910) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2473) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2473) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2473 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 909) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 910) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 911) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 910) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m910 {s : ℕ} (hs : 2473 ≤ s) :
    epeakE s 910 < (1 + (8 / 3) * (2 / 3) ^ 910) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m910

theorem dc_neg_of_ge_m910 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 910)) / 16 + G / (64 * 3 ^ 910))
        + epeakE s 910)
    (hs : 2473 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m910

theorem threshold_m911 : epeakE 2475 911 < (1 + (8 / 3) * (2 / 3) ^ 911) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2475) = ((108 / 125 : ℝ) ^ 128) ^ 19 * (108 / 125 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2475) = ((2 / 3 : ℝ) ^ 128) ^ 19 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2475 + 2)) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 910) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 911) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 912) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 911) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m911 {s : ℕ} (hs : 2475 ≤ s) :
    epeakE s 911 < (1 + (8 / 3) * (2 / 3) ^ 911) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m911

theorem dc_neg_of_ge_m911 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 911)) / 16 + G / (64 * 3 ^ 911))
        + epeakE s 911)
    (hs : 2475 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m911

end CollatzConjecture.EPeakDcThresholdsExt113
