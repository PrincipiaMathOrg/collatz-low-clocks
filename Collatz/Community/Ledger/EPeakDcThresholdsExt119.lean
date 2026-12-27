import Collatz.Community.Ledger.EPeakDcThresholdsExt115

/- [lean-e] dc sign thresholds m=952..959 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt115; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt119

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m952 : epeakE 2586 952 < (1 + (8 / 3) * (2 / 3) ^ 952) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2586) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2586) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2586 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 951) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 952) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 953) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 952) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m952 {s : ℕ} (hs : 2586 ≤ s) :
    epeakE s 952 < (1 + (8 / 3) * (2 / 3) ^ 952) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m952

theorem dc_neg_of_ge_m952 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 952)) / 16 + G / (64 * 3 ^ 952))
        + epeakE s 952)
    (hs : 2586 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m952

theorem threshold_m953 : epeakE 2589 953 < (1 + (8 / 3) * (2 / 3) ^ 953) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2589) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2589) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2589 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 952) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 953) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 954) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 953) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m953 {s : ℕ} (hs : 2589 ≤ s) :
    epeakE s 953 < (1 + (8 / 3) * (2 / 3) ^ 953) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m953

theorem dc_neg_of_ge_m953 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 953)) / 16 + G / (64 * 3 ^ 953))
        + epeakE s 953)
    (hs : 2589 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m953

theorem threshold_m954 : epeakE 2592 954 < (1 + (8 / 3) * (2 / 3) ^ 954) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2592) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2592) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2592 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 953) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 954) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 955) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 954) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m954 {s : ℕ} (hs : 2592 ≤ s) :
    epeakE s 954 < (1 + (8 / 3) * (2 / 3) ^ 954) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m954

theorem dc_neg_of_ge_m954 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 954)) / 16 + G / (64 * 3 ^ 954))
        + epeakE s 954)
    (hs : 2592 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m954

theorem threshold_m955 : epeakE 2594 955 < (1 + (8 / 3) * (2 / 3) ^ 955) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2594) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2594) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2594 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 954) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 955) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 956) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 955) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m955 {s : ℕ} (hs : 2594 ≤ s) :
    epeakE s 955 < (1 + (8 / 3) * (2 / 3) ^ 955) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m955

theorem dc_neg_of_ge_m955 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 955)) / 16 + G / (64 * 3 ^ 955))
        + epeakE s 955)
    (hs : 2594 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m955

theorem threshold_m956 : epeakE 2597 956 < (1 + (8 / 3) * (2 / 3) ^ 956) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2597) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2597) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2597 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 955) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 956) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 957) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 956) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m956 {s : ℕ} (hs : 2597 ≤ s) :
    epeakE s 956 < (1 + (8 / 3) * (2 / 3) ^ 956) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m956

theorem dc_neg_of_ge_m956 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 956)) / 16 + G / (64 * 3 ^ 956))
        + epeakE s 956)
    (hs : 2597 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m956

theorem threshold_m957 : epeakE 2600 957 < (1 + (8 / 3) * (2 / 3) ^ 957) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2600) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2600) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2600 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 956) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 957) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 958) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 957) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m957 {s : ℕ} (hs : 2600 ≤ s) :
    epeakE s 957 < (1 + (8 / 3) * (2 / 3) ^ 957) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m957

theorem dc_neg_of_ge_m957 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 957)) / 16 + G / (64 * 3 ^ 957))
        + epeakE s 957)
    (hs : 2600 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m957

theorem threshold_m958 : epeakE 2603 958 < (1 + (8 / 3) * (2 / 3) ^ 958) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2603) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2603) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2603 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 957) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 958) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 959) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 958) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m958 {s : ℕ} (hs : 2603 ≤ s) :
    epeakE s 958 < (1 + (8 / 3) * (2 / 3) ^ 958) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m958

theorem dc_neg_of_ge_m958 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 958)) / 16 + G / (64 * 3 ^ 958))
        + epeakE s 958)
    (hs : 2603 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m958

theorem threshold_m959 : epeakE 2605 959 < (1 + (8 / 3) * (2 / 3) ^ 959) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2605) = ((108 / 125 : ℝ) ^ 128) ^ 20 * (108 / 125 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2605) = ((2 / 3 : ℝ) ^ 128) ^ 20 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2605 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 958) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 959) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 960) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 959) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m959 {s : ℕ} (hs : 2605 ≤ s) :
    epeakE s 959 < (1 + (8 / 3) * (2 / 3) ^ 959) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m959

theorem dc_neg_of_ge_m959 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 959)) / 16 + G / (64 * 3 ^ 959))
        + epeakE s 959)
    (hs : 2605 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m959

end CollatzConjecture.EPeakDcThresholdsExt119
