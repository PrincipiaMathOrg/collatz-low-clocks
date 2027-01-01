import Collatz.Community.Ledger.EPeakDcThresholdsExt121

-- [lean-e] dc sign thresholds m=1016..1023 (s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt121; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt127

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1016 : epeakE 2760 1016 < (1 + (8 / 3) * (2 / 3) ^ 1016) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2760) = (((108 / 125 : ℝ)) ^ 128) ^ 21 * ((108 / 125 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2760) = (((2 / 3 : ℝ)) ^ 128) ^ 21 * ((2 / 3 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2760 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1015) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1016) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1017) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1016) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1016 {s : ℕ} (hs : 2760 ≤ s) :
    epeakE s 1016 < (1 + (8 / 3) * (2 / 3) ^ 1016) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1016

theorem dc_neg_of_ge_m1016 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1016)) / 16 + G / (64 * 3 ^ 1016))
        + epeakE s 1016)
    (hs : 2760 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1016


theorem threshold_m1017 : epeakE 2762 1017 < (1 + (8 / 3) * (2 / 3) ^ 1017) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2762) = (((108 / 125 : ℝ)) ^ 128) ^ 21 * ((108 / 125 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2762) = (((2 / 3 : ℝ)) ^ 128) ^ 21 * ((2 / 3 : ℝ)) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2762 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1016) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1017) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1018) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1017) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 121 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1017 {s : ℕ} (hs : 2762 ≤ s) :
    epeakE s 1017 < (1 + (8 / 3) * (2 / 3) ^ 1017) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1017

theorem dc_neg_of_ge_m1017 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1017)) / 16 + G / (64 * 3 ^ 1017))
        + epeakE s 1017)
    (hs : 2762 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1017


theorem threshold_m1018 : epeakE 2765 1018 < (1 + (8 / 3) * (2 / 3) ^ 1018) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2765) = (((108 / 125 : ℝ)) ^ 128) ^ 21 * ((108 / 125 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2765) = (((2 / 3 : ℝ)) ^ 128) ^ 21 * ((2 / 3 : ℝ)) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2765 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1017) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1018) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1019) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1018) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 122 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1018 {s : ℕ} (hs : 2765 ≤ s) :
    epeakE s 1018 < (1 + (8 / 3) * (2 / 3) ^ 1018) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1018

theorem dc_neg_of_ge_m1018 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1018)) / 16 + G / (64 * 3 ^ 1018))
        + epeakE s 1018)
    (hs : 2765 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1018


theorem threshold_m1019 : epeakE 2768 1019 < (1 + (8 / 3) * (2 / 3) ^ 1019) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2768) = (((108 / 125 : ℝ)) ^ 128) ^ 21 * ((108 / 125 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2768) = (((2 / 3 : ℝ)) ^ 128) ^ 21 * ((2 / 3 : ℝ)) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2768 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1018) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1019) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1020) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1019) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 123 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1019 {s : ℕ} (hs : 2768 ≤ s) :
    epeakE s 1019 < (1 + (8 / 3) * (2 / 3) ^ 1019) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1019

theorem dc_neg_of_ge_m1019 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1019)) / 16 + G / (64 * 3 ^ 1019))
        + epeakE s 1019)
    (hs : 2768 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1019


theorem threshold_m1020 : epeakE 2771 1020 < (1 + (8 / 3) * (2 / 3) ^ 1020) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2771) = (((108 / 125 : ℝ)) ^ 128) ^ 21 * ((108 / 125 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2771) = (((2 / 3 : ℝ)) ^ 128) ^ 21 * ((2 / 3 : ℝ)) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2771 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1019) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1020) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1021) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1020) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 124 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1020 {s : ℕ} (hs : 2771 ≤ s) :
    epeakE s 1020 < (1 + (8 / 3) * (2 / 3) ^ 1020) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1020

theorem dc_neg_of_ge_m1020 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1020)) / 16 + G / (64 * 3 ^ 1020))
        + epeakE s 1020)
    (hs : 2771 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1020


theorem threshold_m1021 : epeakE 2773 1021 < (1 + (8 / 3) * (2 / 3) ^ 1021) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2773) = (((108 / 125 : ℝ)) ^ 128) ^ 21 * ((108 / 125 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2773) = (((2 / 3 : ℝ)) ^ 128) ^ 21 * ((2 / 3 : ℝ)) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2773 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1020) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1021) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1022) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1021) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 125 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1021 {s : ℕ} (hs : 2773 ≤ s) :
    epeakE s 1021 < (1 + (8 / 3) * (2 / 3) ^ 1021) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1021

theorem dc_neg_of_ge_m1021 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1021)) / 16 + G / (64 * 3 ^ 1021))
        + epeakE s 1021)
    (hs : 2773 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1021


theorem threshold_m1022 : epeakE 2776 1022 < (1 + (8 / 3) * (2 / 3) ^ 1022) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2776) = (((108 / 125 : ℝ)) ^ 128) ^ 21 * ((108 / 125 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2776) = (((2 / 3 : ℝ)) ^ 128) ^ 21 * ((2 / 3 : ℝ)) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2776 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1021) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1022) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1023) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1022) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 126 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1022 {s : ℕ} (hs : 2776 ≤ s) :
    epeakE s 1022 < (1 + (8 / 3) * (2 / 3) ^ 1022) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1022

theorem dc_neg_of_ge_m1022 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1022)) / 16 + G / (64 * 3 ^ 1022))
        + epeakE s 1022)
    (hs : 2776 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1022


theorem threshold_m1023 : epeakE 2779 1023 < (1 + (8 / 3) * (2 / 3) ^ 1023) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2779) = (((108 / 125 : ℝ)) ^ 128) ^ 21 * ((108 / 125 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2779) = (((2 / 3 : ℝ)) ^ 128) ^ 21 * ((2 / 3 : ℝ)) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2779 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1022) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1023) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1024) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 1023) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 127 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1023 {s : ℕ} (hs : 2779 ≤ s) :
    epeakE s 1023 < (1 + (8 / 3) * (2 / 3) ^ 1023) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1023

theorem dc_neg_of_ge_m1023 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1023)) / 16 + G / (64 * 3 ^ 1023))
        + epeakE s 1023)
    (hs : 2779 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1023


end CollatzConjecture.EPeakDcThresholdsExt127
