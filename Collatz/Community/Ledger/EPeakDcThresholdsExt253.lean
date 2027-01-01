import Collatz.Community.Ledger.EPeakDcThresholdsExt243

-- [lean-e] dc sign thresholds m=2024..2031 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt243; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt253

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2024 : epeakE 5491 2024 < (1 + (8 / 3) * (2 / 3) ^ 2024) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5491) = (((108 / 125 : ℝ)) ^ 128) ^ 42 * ((108 / 125 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5491) = (((2 / 3 : ℝ)) ^ 128) ^ 42 * ((2 / 3 : ℝ)) ^ 115 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5493) = (((2 : ℝ)) ^ 128) ^ 42 * ((2 : ℝ)) ^ 117 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2023) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 103 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2024) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2025) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2024) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2024 {s : ℕ} (hs : 5491 ≤ s) :
    epeakE s 2024 < (1 + (8 / 3) * (2 / 3) ^ 2024) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2024

theorem dc_neg_of_ge_m2024 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2024)) / 16 + G / (64 * 3 ^ 2024))
        + epeakE s 2024)
    (hs : 5491 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2024

theorem threshold_m2025 : epeakE 5494 2025 < (1 + (8 / 3) * (2 / 3) ^ 2025) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5494) = (((108 / 125 : ℝ)) ^ 128) ^ 42 * ((108 / 125 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5494) = (((2 / 3 : ℝ)) ^ 128) ^ 42 * ((2 / 3 : ℝ)) ^ 118 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5496) = (((2 : ℝ)) ^ 128) ^ 42 * ((2 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2024) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2025) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2026) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2025) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2025 {s : ℕ} (hs : 5494 ≤ s) :
    epeakE s 2025 < (1 + (8 / 3) * (2 / 3) ^ 2025) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2025

theorem dc_neg_of_ge_m2025 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2025)) / 16 + G / (64 * 3 ^ 2025))
        + epeakE s 2025)
    (hs : 5494 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2025

theorem threshold_m2026 : epeakE 5496 2026 < (1 + (8 / 3) * (2 / 3) ^ 2026) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5496) = (((108 / 125 : ℝ)) ^ 128) ^ 42 * ((108 / 125 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5496) = (((2 / 3 : ℝ)) ^ 128) ^ 42 * ((2 / 3 : ℝ)) ^ 120 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5498) = (((2 : ℝ)) ^ 128) ^ 42 * ((2 : ℝ)) ^ 122 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2025) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 105 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2026) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2027) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2026) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2026 {s : ℕ} (hs : 5496 ≤ s) :
    epeakE s 2026 < (1 + (8 / 3) * (2 / 3) ^ 2026) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2026

theorem dc_neg_of_ge_m2026 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2026)) / 16 + G / (64 * 3 ^ 2026))
        + epeakE s 2026)
    (hs : 5496 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2026

theorem threshold_m2027 : epeakE 5499 2027 < (1 + (8 / 3) * (2 / 3) ^ 2027) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5499) = (((108 / 125 : ℝ)) ^ 128) ^ 42 * ((108 / 125 : ℝ)) ^ 123 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5499) = (((2 / 3 : ℝ)) ^ 128) ^ 42 * ((2 / 3 : ℝ)) ^ 123 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5501) = (((2 : ℝ)) ^ 128) ^ 42 * ((2 : ℝ)) ^ 125 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2026) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2027) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2028) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2027) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2027 {s : ℕ} (hs : 5499 ≤ s) :
    epeakE s 2027 < (1 + (8 / 3) * (2 / 3) ^ 2027) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2027

theorem dc_neg_of_ge_m2027 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2027)) / 16 + G / (64 * 3 ^ 2027))
        + epeakE s 2027)
    (hs : 5499 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2027

theorem threshold_m2028 : epeakE 5502 2028 < (1 + (8 / 3) * (2 / 3) ^ 2028) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5502) = (((108 / 125 : ℝ)) ^ 128) ^ 42 * ((108 / 125 : ℝ)) ^ 126 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5502) = (((2 / 3 : ℝ)) ^ 128) ^ 42 * ((2 / 3 : ℝ)) ^ 126 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5504) = (((2 : ℝ)) ^ 128) ^ 43 * ((2 : ℝ)) ^ 0 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2027) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 107 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2028) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2029) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2028) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2028 {s : ℕ} (hs : 5502 ≤ s) :
    epeakE s 2028 < (1 + (8 / 3) * (2 / 3) ^ 2028) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2028

theorem dc_neg_of_ge_m2028 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2028)) / 16 + G / (64 * 3 ^ 2028))
        + epeakE s 2028)
    (hs : 5502 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2028

theorem threshold_m2029 : epeakE 5504 2029 < (1 + (8 / 3) * (2 / 3) ^ 2029) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5504) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 0 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5504) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 0 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5506) = (((2 : ℝ)) ^ 128) ^ 43 * ((2 : ℝ)) ^ 2 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2028) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 108 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2029) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2030) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2029) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2029 {s : ℕ} (hs : 5504 ≤ s) :
    epeakE s 2029 < (1 + (8 / 3) * (2 / 3) ^ 2029) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2029

theorem dc_neg_of_ge_m2029 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2029)) / 16 + G / (64 * 3 ^ 2029))
        + epeakE s 2029)
    (hs : 5504 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2029

theorem threshold_m2030 : epeakE 5507 2030 < (1 + (8 / 3) * (2 / 3) ^ 2030) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5507) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5507) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 3 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5509) = (((2 : ℝ)) ^ 128) ^ 43 * ((2 : ℝ)) ^ 5 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2029) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2030) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2031) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2030) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2030 {s : ℕ} (hs : 5507 ≤ s) :
    epeakE s 2030 < (1 + (8 / 3) * (2 / 3) ^ 2030) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2030

theorem dc_neg_of_ge_m2030 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2030)) / 16 + G / (64 * 3 ^ 2030))
        + epeakE s 2030)
    (hs : 5507 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2030

theorem threshold_m2031 : epeakE 5510 2031 < (1 + (8 / 3) * (2 / 3) ^ 2031) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 5510) = (((108 / 125 : ℝ)) ^ 128) ^ 43 * ((108 / 125 : ℝ)) ^ 6 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 5510) = (((2 / 3 : ℝ)) ^ 128) ^ 43 * ((2 / 3 : ℝ)) ^ 6 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 5512) = (((2 : ℝ)) ^ 128) ^ 43 * ((2 : ℝ)) ^ 8 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 2030) = (((2 : ℝ)) ^ 128) ^ 15 * ((2 : ℝ)) ^ 110 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2031) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 2032) = (((3 : ℝ)) ^ 128) ^ 15 * ((3 : ℝ)) ^ 112 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2031) = (((2 / 3 : ℝ)) ^ 128) ^ 15 * ((2 / 3 : ℝ)) ^ 111 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2031 {s : ℕ} (hs : 5510 ≤ s) :
    epeakE s 2031 < (1 + (8 / 3) * (2 / 3) ^ 2031) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2031

theorem dc_neg_of_ge_m2031 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2031)) / 16 + G / (64 * 3 ^ 2031))
        + epeakE s 2031)
    (hs : 5510 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2031

end CollatzConjecture.EPeakDcThresholdsExt253
