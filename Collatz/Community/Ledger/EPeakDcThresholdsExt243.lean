import Collatz.Community.Ledger.EPeakDcThresholdsExt237

-- [lean-e] dc sign thresholds m=1944..1951 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt237; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt243

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1944 : epeakE 5274 1944 < (1 + (8 / 3) * (2 / 3) ^ 1944) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5274) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 26 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5274) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 26 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5276) = (((2 : ℝ)) ^ 128) ^ 41 * ((2 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1943) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 23 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1944) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 24 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1945) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 25 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1944) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 24 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1944 {s : ℕ} (hs : 5274 ≤ s) :
    epeakE s 1944 < (1 + (8 / 3) * (2 / 3) ^ 1944) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1944

theorem dc_neg_of_ge_m1944 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1944)) / 16 + G / (64 * 3 ^ 1944))
        + epeakE s 1944)
    (hs : 5274 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1944

theorem threshold_m1945 : epeakE 5277 1945 < (1 + (8 / 3) * (2 / 3) ^ 1945) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5277) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 29 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5277) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 29 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5279) = (((2 : ℝ)) ^ 128) ^ 41 * ((2 : ℝ)) ^ 31 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1944) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 24 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1945) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 25 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1946) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 26 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1945) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1945 {s : ℕ} (hs : 5277 ≤ s) :
    epeakE s 1945 < (1 + (8 / 3) * (2 / 3) ^ 1945) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1945

theorem dc_neg_of_ge_m1945 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1945)) / 16 + G / (64 * 3 ^ 1945))
        + epeakE s 1945)
    (hs : 5277 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1945

theorem threshold_m1946 : epeakE 5280 1946 < (1 + (8 / 3) * (2 / 3) ^ 1946) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5280) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5280) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5282) = (((2 : ℝ)) ^ 128) ^ 41 * ((2 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1945) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 25 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1946) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 26 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1947) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 27 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1946) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 26 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1946 {s : ℕ} (hs : 5280 ≤ s) :
    epeakE s 1946 < (1 + (8 / 3) * (2 / 3) ^ 1946) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1946

theorem dc_neg_of_ge_m1946 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1946)) / 16 + G / (64 * 3 ^ 1946))
        + epeakE s 1946)
    (hs : 5280 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1946

theorem threshold_m1947 : epeakE 5282 1947 < (1 + (8 / 3) * (2 / 3) ^ 1947) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5282) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5282) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 34 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5284) = (((2 : ℝ)) ^ 128) ^ 41 * ((2 : ℝ)) ^ 36 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1946) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 26 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1947) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 27 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1948) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1947) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 27 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1947 {s : ℕ} (hs : 5282 ≤ s) :
    epeakE s 1947 < (1 + (8 / 3) * (2 / 3) ^ 1947) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1947

theorem dc_neg_of_ge_m1947 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1947)) / 16 + G / (64 * 3 ^ 1947))
        + epeakE s 1947)
    (hs : 5282 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1947

theorem threshold_m1948 : epeakE 5285 1948 < (1 + (8 / 3) * (2 / 3) ^ 1948) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5285) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 37 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5285) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 37 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5287) = (((2 : ℝ)) ^ 128) ^ 41 * ((2 : ℝ)) ^ 39 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1947) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 27 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1948) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1949) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 29 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1948) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1948 {s : ℕ} (hs : 5285 ≤ s) :
    epeakE s 1948 < (1 + (8 / 3) * (2 / 3) ^ 1948) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1948

theorem dc_neg_of_ge_m1948 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1948)) / 16 + G / (64 * 3 ^ 1948))
        + epeakE s 1948)
    (hs : 5285 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1948

theorem threshold_m1949 : epeakE 5288 1949 < (1 + (8 / 3) * (2 / 3) ^ 1949) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5288) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5288) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 40 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5290) = (((2 : ℝ)) ^ 128) ^ 41 * ((2 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1948) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 28 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1949) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 29 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1950) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 30 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1949) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 29 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1949 {s : ℕ} (hs : 5288 ≤ s) :
    epeakE s 1949 < (1 + (8 / 3) * (2 / 3) ^ 1949) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1949

theorem dc_neg_of_ge_m1949 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1949)) / 16 + G / (64 * 3 ^ 1949))
        + epeakE s 1949)
    (hs : 5288 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1949

theorem threshold_m1950 : epeakE 5290 1950 < (1 + (8 / 3) * (2 / 3) ^ 1950) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5290) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5290) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 42 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5292) = (((2 : ℝ)) ^ 128) ^ 41 * ((2 : ℝ)) ^ 44 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1949) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 29 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1950) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 30 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1951) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 31 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1950) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 30 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1950 {s : ℕ} (hs : 5290 ≤ s) :
    epeakE s 1950 < (1 + (8 / 3) * (2 / 3) ^ 1950) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1950

theorem dc_neg_of_ge_m1950 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1950)) / 16 + G / (64 * 3 ^ 1950))
        + epeakE s 1950)
    (hs : 5290 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1950

theorem threshold_m1951 : epeakE 5293 1951 < (1 + (8 / 3) * (2 / 3) ^ 1951) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5293) = (((108 / 125 : ℝ)) ^ 128) ^ 41 * ((108 / 125 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5293) = (((2 / 3 : ℝ)) ^ 128) ^ 41 * ((2 / 3 : ℝ)) ^ 45 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5295) = (((2 : ℝ)) ^ 128) ^ 41 * ((2 : ℝ)) ^ 47 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 1950) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 30 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1951) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 31 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 1952) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 32 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1951) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 31 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1951 {s : ℕ} (hs : 5293 ≤ s) :
    epeakE s 1951 < (1 + (8 / 3) * (2 / 3) ^ 1951) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1951

theorem dc_neg_of_ge_m1951 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1951)) / 16 + G / (64 * 3 ^ 1951))
        + epeakE s 1951)
    (hs : 5293 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1951

end CollatzConjecture.EPeakDcThresholdsExt243
