import Collatz.Community.Ledger.EPeakDcThresholdsExt115

/- [lean-e] dc sign thresholds m=944..951 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext117 held by tcejvan19 unlanded at claim time, imports landed Ext115 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt118

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m944 : epeakE 2565 944 < (1 + (8 / 3) * (2 / 3) ^ 944) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2565) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2565) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2565 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 943) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 944) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 945) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 944) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m944 {s : ℕ} (hs : 2565 ≤ s) :
    epeakE s 944 < (1 + (8 / 3) * (2 / 3) ^ 944) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m944

theorem dc_neg_of_ge_m944 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 944)) / 16 + G / (64 * 3 ^ 944))
        + epeakE s 944)
    (hs : 2565 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m944

theorem threshold_m945 : epeakE 2567 945 < (1 + (8 / 3) * (2 / 3) ^ 945) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2567) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2567) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2567 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 944) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 945) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 946) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 945) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m945 {s : ℕ} (hs : 2567 ≤ s) :
    epeakE s 945 < (1 + (8 / 3) * (2 / 3) ^ 945) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m945

theorem dc_neg_of_ge_m945 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 945)) / 16 + G / (64 * 3 ^ 945))
        + epeakE s 945)
    (hs : 2567 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m945

theorem threshold_m946 : epeakE 2570 946 < (1 + (8 / 3) * (2 / 3) ^ 946) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2570) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2570) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2570 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 945) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 946) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 947) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 946) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m946 {s : ℕ} (hs : 2570 ≤ s) :
    epeakE s 946 < (1 + (8 / 3) * (2 / 3) ^ 946) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m946

theorem dc_neg_of_ge_m946 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 946)) / 16 + G / (64 * 3 ^ 946))
        + epeakE s 946)
    (hs : 2570 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m946

theorem threshold_m947 : epeakE 2573 947 < (1 + (8 / 3) * (2 / 3) ^ 947) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2573) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2573) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2573 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 946) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 947) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 948) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 947) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m947 {s : ℕ} (hs : 2573 ≤ s) :
    epeakE s 947 < (1 + (8 / 3) * (2 / 3) ^ 947) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m947

theorem dc_neg_of_ge_m947 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 947)) / 16 + G / (64 * 3 ^ 947))
        + epeakE s 947)
    (hs : 2573 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m947

theorem threshold_m948 : epeakE 2576 948 < (1 + (8 / 3) * (2 / 3) ^ 948) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2576) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2576) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2576 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 947) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 948) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 949) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 948) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m948 {s : ℕ} (hs : 2576 ≤ s) :
    epeakE s 948 < (1 + (8 / 3) * (2 / 3) ^ 948) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m948

theorem dc_neg_of_ge_m948 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 948)) / 16 + G / (64 * 3 ^ 948))
        + epeakE s 948)
    (hs : 2576 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m948

theorem threshold_m949 : epeakE 2578 949 < (1 + (8 / 3) * (2 / 3) ^ 949) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2578) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2578) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2578 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 948) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 949) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 950) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 949) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m949 {s : ℕ} (hs : 2578 ≤ s) :
    epeakE s 949 < (1 + (8 / 3) * (2 / 3) ^ 949) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m949

theorem dc_neg_of_ge_m949 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 949)) / 16 + G / (64 * 3 ^ 949))
        + epeakE s 949)
    (hs : 2578 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m949

theorem threshold_m950 : epeakE 2581 950 < (1 + (8 / 3) * (2 / 3) ^ 950) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2581) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2581) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2581 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 949) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 950) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 951) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 950) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m950 {s : ℕ} (hs : 2581 ≤ s) :
    epeakE s 950 < (1 + (8 / 3) * (2 / 3) ^ 950) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m950

theorem dc_neg_of_ge_m950 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 950)) / 16 + G / (64 * 3 ^ 950))
        + epeakE s 950)
    (hs : 2581 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m950

theorem threshold_m951 : epeakE 2584 951 < (1 + (8 / 3) * (2 / 3) ^ 951) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2584) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2584) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2584 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 950) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 951) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 952) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 951) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m951 {s : ℕ} (hs : 2584 ≤ s) :
    epeakE s 951 < (1 + (8 / 3) * (2 / 3) ^ 951) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m951

theorem dc_neg_of_ge_m951 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 951)) / 16 + G / (64 * 3 ^ 951))
        + epeakE s 951)
    (hs : 2584 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m951

end CollatzConjecture.EPeakDcThresholdsExt118
