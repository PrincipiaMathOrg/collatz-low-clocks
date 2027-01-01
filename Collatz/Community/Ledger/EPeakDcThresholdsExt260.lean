import Collatz.Community.Ledger.EPeakDcThresholdsExt251

/- [lean-e] dc sign thresholds m=2080..2087 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext253-259 held unlanded at claim time, imports landed Ext251 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt260

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2080 : epeakE 5643 2080 < (1 + (8 / 3) * (2 / 3) ^ 2080) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5643) = ((108 / 125 : ℝ) ^ 128) ^ 44 * (108 / 125 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5643) = ((2 / 3 : ℝ) ^ 128) ^ 44 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5643 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2079) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2080) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2081) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2080) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2080 {s : ℕ} (hs : 5643 ≤ s) :
    epeakE s 2080 < (1 + (8 / 3) * (2 / 3) ^ 2080) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2080

theorem dc_neg_of_ge_m2080 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2080)) / 16 + G / (64 * 3 ^ 2080))
        + epeakE s 2080)
    (hs : 5643 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2080

theorem threshold_m2081 : epeakE 5645 2081 < (1 + (8 / 3) * (2 / 3) ^ 2081) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5645) = ((108 / 125 : ℝ) ^ 128) ^ 44 * (108 / 125 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5645) = ((2 / 3 : ℝ) ^ 128) ^ 44 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5645 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2080) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2081) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2082) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2081) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2081 {s : ℕ} (hs : 5645 ≤ s) :
    epeakE s 2081 < (1 + (8 / 3) * (2 / 3) ^ 2081) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2081

theorem dc_neg_of_ge_m2081 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2081)) / 16 + G / (64 * 3 ^ 2081))
        + epeakE s 2081)
    (hs : 5645 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2081

theorem threshold_m2082 : epeakE 5648 2082 < (1 + (8 / 3) * (2 / 3) ^ 2082) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5648) = ((108 / 125 : ℝ) ^ 128) ^ 44 * (108 / 125 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5648) = ((2 / 3 : ℝ) ^ 128) ^ 44 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5648 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2081) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2082) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2083) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2082) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2082 {s : ℕ} (hs : 5648 ≤ s) :
    epeakE s 2082 < (1 + (8 / 3) * (2 / 3) ^ 2082) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2082

theorem dc_neg_of_ge_m2082 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2082)) / 16 + G / (64 * 3 ^ 2082))
        + epeakE s 2082)
    (hs : 5648 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2082

theorem threshold_m2083 : epeakE 5651 2083 < (1 + (8 / 3) * (2 / 3) ^ 2083) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5651) = ((108 / 125 : ℝ) ^ 128) ^ 44 * (108 / 125 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5651) = ((2 / 3 : ℝ) ^ 128) ^ 44 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5651 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2082) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2083) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2084) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2083) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2083 {s : ℕ} (hs : 5651 ≤ s) :
    epeakE s 2083 < (1 + (8 / 3) * (2 / 3) ^ 2083) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2083

theorem dc_neg_of_ge_m2083 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2083)) / 16 + G / (64 * 3 ^ 2083))
        + epeakE s 2083)
    (hs : 5651 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2083

theorem threshold_m2084 : epeakE 5654 2084 < (1 + (8 / 3) * (2 / 3) ^ 2084) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5654) = ((108 / 125 : ℝ) ^ 128) ^ 44 * (108 / 125 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5654) = ((2 / 3 : ℝ) ^ 128) ^ 44 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5654 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2083) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2084) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2085) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2084) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2084 {s : ℕ} (hs : 5654 ≤ s) :
    epeakE s 2084 < (1 + (8 / 3) * (2 / 3) ^ 2084) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2084

theorem dc_neg_of_ge_m2084 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2084)) / 16 + G / (64 * 3 ^ 2084))
        + epeakE s 2084)
    (hs : 5654 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2084

theorem threshold_m2085 : epeakE 5656 2085 < (1 + (8 / 3) * (2 / 3) ^ 2085) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5656) = ((108 / 125 : ℝ) ^ 128) ^ 44 * (108 / 125 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5656) = ((2 / 3 : ℝ) ^ 128) ^ 44 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5656 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2084) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2085) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2086) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2085) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2085 {s : ℕ} (hs : 5656 ≤ s) :
    epeakE s 2085 < (1 + (8 / 3) * (2 / 3) ^ 2085) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2085

theorem dc_neg_of_ge_m2085 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2085)) / 16 + G / (64 * 3 ^ 2085))
        + epeakE s 2085)
    (hs : 5656 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2085

theorem threshold_m2086 : epeakE 5659 2086 < (1 + (8 / 3) * (2 / 3) ^ 2086) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5659) = ((108 / 125 : ℝ) ^ 128) ^ 44 * (108 / 125 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5659) = ((2 / 3 : ℝ) ^ 128) ^ 44 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5659 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2085) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2086) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2087) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2086) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2086 {s : ℕ} (hs : 5659 ≤ s) :
    epeakE s 2086 < (1 + (8 / 3) * (2 / 3) ^ 2086) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2086

theorem dc_neg_of_ge_m2086 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2086)) / 16 + G / (64 * 3 ^ 2086))
        + epeakE s 2086)
    (hs : 5659 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2086

theorem threshold_m2087 : epeakE 5662 2087 < (1 + (8 / 3) * (2 / 3) ^ 2087) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5662) = ((108 / 125 : ℝ) ^ 128) ^ 44 * (108 / 125 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5662) = ((2 / 3 : ℝ) ^ 128) ^ 44 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5662 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2086) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2087) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2088) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2087) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2087 {s : ℕ} (hs : 5662 ≤ s) :
    epeakE s 2087 < (1 + (8 / 3) * (2 / 3) ^ 2087) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2087

theorem dc_neg_of_ge_m2087 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2087)) / 16 + G / (64 * 3 ^ 2087))
        + epeakE s 2087)
    (hs : 5662 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2087

end CollatzConjecture.EPeakDcThresholdsExt260
