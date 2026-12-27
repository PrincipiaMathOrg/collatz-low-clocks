import Collatz.Community.Ledger.EPeakDcThresholdsExt265

-- [lean-e] dc sign thresholds m=2176..2183 (s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt265; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt272

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2176 : epeakE 5903 2176 < (1 + (8 / 3) * (2 / 3) ^ 2176) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5903) = (((108 / 125 : ℝ)) ^ 128) ^ 46 * ((108 / 125 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5903) = (((2 / 3 : ℝ)) ^ 128) ^ 46 * ((2 / 3 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5903 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2175) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2176) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2177) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2176) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2176 {s : ℕ} (hs : 5903 ≤ s) :
    epeakE s 2176 < (1 + (8 / 3) * (2 / 3) ^ 2176) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2176

theorem dc_neg_of_ge_m2176 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2176)) / 16 + G / (64 * 3 ^ 2176))
        + epeakE s 2176)
    (hs : 5903 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2176


theorem threshold_m2177 : epeakE 5905 2177 < (1 + (8 / 3) * (2 / 3) ^ 2177) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5905) = (((108 / 125 : ℝ)) ^ 128) ^ 46 * ((108 / 125 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5905) = (((2 / 3 : ℝ)) ^ 128) ^ 46 * ((2 / 3 : ℝ)) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5905 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2176) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2177) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2178) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2177) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 1 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2177 {s : ℕ} (hs : 5905 ≤ s) :
    epeakE s 2177 < (1 + (8 / 3) * (2 / 3) ^ 2177) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2177

theorem dc_neg_of_ge_m2177 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2177)) / 16 + G / (64 * 3 ^ 2177))
        + epeakE s 2177)
    (hs : 5905 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2177


theorem threshold_m2178 : epeakE 5908 2178 < (1 + (8 / 3) * (2 / 3) ^ 2178) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5908) = (((108 / 125 : ℝ)) ^ 128) ^ 46 * ((108 / 125 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5908) = (((2 / 3 : ℝ)) ^ 128) ^ 46 * ((2 / 3 : ℝ)) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5908 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2177) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2178) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2179) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2178) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2178 {s : ℕ} (hs : 5908 ≤ s) :
    epeakE s 2178 < (1 + (8 / 3) * (2 / 3) ^ 2178) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2178

theorem dc_neg_of_ge_m2178 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2178)) / 16 + G / (64 * 3 ^ 2178))
        + epeakE s 2178)
    (hs : 5908 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2178


theorem threshold_m2179 : epeakE 5911 2179 < (1 + (8 / 3) * (2 / 3) ^ 2179) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5911) = (((108 / 125 : ℝ)) ^ 128) ^ 46 * ((108 / 125 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5911) = (((2 / 3 : ℝ)) ^ 128) ^ 46 * ((2 / 3 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5911 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2178) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2179) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2180) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2179) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2179 {s : ℕ} (hs : 5911 ≤ s) :
    epeakE s 2179 < (1 + (8 / 3) * (2 / 3) ^ 2179) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2179

theorem dc_neg_of_ge_m2179 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2179)) / 16 + G / (64 * 3 ^ 2179))
        + epeakE s 2179)
    (hs : 5911 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2179


theorem threshold_m2180 : epeakE 5914 2180 < (1 + (8 / 3) * (2 / 3) ^ 2180) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5914) = (((108 / 125 : ℝ)) ^ 128) ^ 46 * ((108 / 125 : ℝ)) ^ 26 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5914) = (((2 / 3 : ℝ)) ^ 128) ^ 46 * ((2 / 3 : ℝ)) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5914 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2179) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2180) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2181) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2180) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 4 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2180 {s : ℕ} (hs : 5914 ≤ s) :
    epeakE s 2180 < (1 + (8 / 3) * (2 / 3) ^ 2180) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2180

theorem dc_neg_of_ge_m2180 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2180)) / 16 + G / (64 * 3 ^ 2180))
        + epeakE s 2180)
    (hs : 5914 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2180


theorem threshold_m2181 : epeakE 5916 2181 < (1 + (8 / 3) * (2 / 3) ^ 2181) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5916) = (((108 / 125 : ℝ)) ^ 128) ^ 46 * ((108 / 125 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5916) = (((2 / 3 : ℝ)) ^ 128) ^ 46 * ((2 / 3 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5916 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2180) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2181) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2182) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2181) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2181 {s : ℕ} (hs : 5916 ≤ s) :
    epeakE s 2181 < (1 + (8 / 3) * (2 / 3) ^ 2181) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2181

theorem dc_neg_of_ge_m2181 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2181)) / 16 + G / (64 * 3 ^ 2181))
        + epeakE s 2181)
    (hs : 5916 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2181


theorem threshold_m2182 : epeakE 5919 2182 < (1 + (8 / 3) * (2 / 3) ^ 2182) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5919) = (((108 / 125 : ℝ)) ^ 128) ^ 46 * ((108 / 125 : ℝ)) ^ 31 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5919) = (((2 / 3 : ℝ)) ^ 128) ^ 46 * ((2 / 3 : ℝ)) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5919 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2181) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2182) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2183) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2182) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2182 {s : ℕ} (hs : 5919 ≤ s) :
    epeakE s 2182 < (1 + (8 / 3) * (2 / 3) ^ 2182) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2182

theorem dc_neg_of_ge_m2182 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2182)) / 16 + G / (64 * 3 ^ 2182))
        + epeakE s 2182)
    (hs : 5919 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2182


theorem threshold_m2183 : epeakE 5922 2183 < (1 + (8 / 3) * (2 / 3) ^ 2183) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5922) = (((108 / 125 : ℝ)) ^ 128) ^ 46 * ((108 / 125 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5922) = (((2 / 3 : ℝ)) ^ 128) ^ 46 * ((2 / 3 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5922 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2182) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2183) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2184) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2183) = (((2 / 3 : ℝ)) ^ 128) ^ 17 * ((2 / 3 : ℝ)) ^ 7 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2183 {s : ℕ} (hs : 5922 ≤ s) :
    epeakE s 2183 < (1 + (8 / 3) * (2 / 3) ^ 2183) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2183

theorem dc_neg_of_ge_m2183 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2183)) / 16 + G / (64 * 3 ^ 2183))
        + epeakE s 2183)
    (hs : 5922 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2183


end CollatzConjecture.EPeakDcThresholdsExt272
