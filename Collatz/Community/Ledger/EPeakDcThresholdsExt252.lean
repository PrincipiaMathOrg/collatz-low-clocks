import Collatz.Community.Ledger.EPeakDcThresholdsExt240

/- [lean-e] dc sign thresholds m=2016..2023 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt240; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt252

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2016 : epeakE 5469 2016 < (1 + (8 / 3) * (2 / 3) ^ 2016) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5469) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5469) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5469 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2015) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2016) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2017) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2016) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2016 {s : ℕ} (hs : 5469 ≤ s) :
    epeakE s 2016 < (1 + (8 / 3) * (2 / 3) ^ 2016) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2016

theorem dc_neg_of_ge_m2016 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2016)) / 16 + G / (64 * 3 ^ 2016))
        + epeakE s 2016)
    (hs : 5469 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2016

theorem threshold_m2017 : epeakE 5472 2017 < (1 + (8 / 3) * (2 / 3) ^ 2017) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5472) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5472) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5472 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2016) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2017) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2018) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2017) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2017 {s : ℕ} (hs : 5472 ≤ s) :
    epeakE s 2017 < (1 + (8 / 3) * (2 / 3) ^ 2017) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2017

theorem dc_neg_of_ge_m2017 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2017)) / 16 + G / (64 * 3 ^ 2017))
        + epeakE s 2017)
    (hs : 5472 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2017

theorem threshold_m2018 : epeakE 5475 2018 < (1 + (8 / 3) * (2 / 3) ^ 2018) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5475) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5475) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5475 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2017) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2018) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2019) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2018) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2018 {s : ℕ} (hs : 5475 ≤ s) :
    epeakE s 2018 < (1 + (8 / 3) * (2 / 3) ^ 2018) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2018

theorem dc_neg_of_ge_m2018 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2018)) / 16 + G / (64 * 3 ^ 2018))
        + epeakE s 2018)
    (hs : 5475 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2018

theorem threshold_m2019 : epeakE 5477 2019 < (1 + (8 / 3) * (2 / 3) ^ 2019) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5477) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5477) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5477 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2018) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2019) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2020) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2019) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2019 {s : ℕ} (hs : 5477 ≤ s) :
    epeakE s 2019 < (1 + (8 / 3) * (2 / 3) ^ 2019) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2019

theorem dc_neg_of_ge_m2019 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2019)) / 16 + G / (64 * 3 ^ 2019))
        + epeakE s 2019)
    (hs : 5477 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2019

theorem threshold_m2020 : epeakE 5480 2020 < (1 + (8 / 3) * (2 / 3) ^ 2020) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5480) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5480) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5480 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2019) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2020) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2021) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2020) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2020 {s : ℕ} (hs : 5480 ≤ s) :
    epeakE s 2020 < (1 + (8 / 3) * (2 / 3) ^ 2020) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2020

theorem dc_neg_of_ge_m2020 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2020)) / 16 + G / (64 * 3 ^ 2020))
        + epeakE s 2020)
    (hs : 5480 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2020

theorem threshold_m2021 : epeakE 5483 2021 < (1 + (8 / 3) * (2 / 3) ^ 2021) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5483) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5483) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5483 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2020) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2021) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2022) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2021) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2021 {s : ℕ} (hs : 5483 ≤ s) :
    epeakE s 2021 < (1 + (8 / 3) * (2 / 3) ^ 2021) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2021

theorem dc_neg_of_ge_m2021 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2021)) / 16 + G / (64 * 3 ^ 2021))
        + epeakE s 2021)
    (hs : 5483 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2021

theorem threshold_m2022 : epeakE 5486 2022 < (1 + (8 / 3) * (2 / 3) ^ 2022) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5486) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5486) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5486 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2021) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2022) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2023) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2022) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2022 {s : ℕ} (hs : 5486 ≤ s) :
    epeakE s 2022 < (1 + (8 / 3) * (2 / 3) ^ 2022) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2022

theorem dc_neg_of_ge_m2022 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2022)) / 16 + G / (64 * 3 ^ 2022))
        + epeakE s 2022)
    (hs : 5486 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2022

theorem threshold_m2023 : epeakE 5488 2023 < (1 + (8 / 3) * (2 / 3) ^ 2023) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5488) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5488) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5488 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2022) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2023) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2024) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2023) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2023 {s : ℕ} (hs : 5488 ≤ s) :
    epeakE s 2023 < (1 + (8 / 3) * (2 / 3) ^ 2023) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2023

theorem dc_neg_of_ge_m2023 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2023)) / 16 + G / (64 * 3 ^ 2023))
        + epeakE s 2023)
    (hs : 5488 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2023

end CollatzConjecture.EPeakDcThresholdsExt252
