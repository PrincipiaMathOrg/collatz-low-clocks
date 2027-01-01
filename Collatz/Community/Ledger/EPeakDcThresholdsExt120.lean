import Collatz.Community.Ledger.EPeakDcThresholdsExt112

-- [lean-e] dc sign thresholds m=960..967 (minimal s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt112; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P bounds and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt120

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m960 : epeakE 2608 960 < (1 + (8 / 3) * (2 / 3) ^ 960) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2608) = (((108 / 125 : ℝ)) ^ 128) ^ 20 * ((108 / 125 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2608) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2608 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 959) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 63 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 960) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 961) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 65 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 960) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m960 {s : ℕ} (hs : 2608 ≤ s) :
    epeakE s 960 < (1 + (8 / 3) * (2 / 3) ^ 960) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m960

theorem dc_neg_of_ge_m960 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 960)) / 16 + G / (64 * 3 ^ 960))
        + epeakE s 960)
    (hs : 2608 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m960


theorem threshold_m961 : epeakE 2611 961 < (1 + (8 / 3) * (2 / 3) ^ 961) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2611) = (((108 / 125 : ℝ)) ^ 128) ^ 20 * ((108 / 125 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2611) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2611 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 960) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 961) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 65 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 962) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 961) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 65 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m961 {s : ℕ} (hs : 2611 ≤ s) :
    epeakE s 961 < (1 + (8 / 3) * (2 / 3) ^ 961) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m961

theorem dc_neg_of_ge_m961 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 961)) / 16 + G / (64 * 3 ^ 961))
        + epeakE s 961)
    (hs : 2611 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m961


theorem threshold_m962 : epeakE 2613 962 < (1 + (8 / 3) * (2 / 3) ^ 962) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2613) = (((108 / 125 : ℝ)) ^ 128) ^ 20 * ((108 / 125 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2613) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2613 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 961) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 65 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 962) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 963) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 67 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 962) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m962 {s : ℕ} (hs : 2613 ≤ s) :
    epeakE s 962 < (1 + (8 / 3) * (2 / 3) ^ 962) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m962

theorem dc_neg_of_ge_m962 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 962)) / 16 + G / (64 * 3 ^ 962))
        + epeakE s 962)
    (hs : 2613 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m962


theorem threshold_m963 : epeakE 2616 963 < (1 + (8 / 3) * (2 / 3) ^ 963) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2616) = (((108 / 125 : ℝ)) ^ 128) ^ 20 * ((108 / 125 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2616) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2616 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 962) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 963) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 67 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 964) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 68 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 963) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 67 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m963 {s : ℕ} (hs : 2616 ≤ s) :
    epeakE s 963 < (1 + (8 / 3) * (2 / 3) ^ 963) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m963

theorem dc_neg_of_ge_m963 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 963)) / 16 + G / (64 * 3 ^ 963))
        + epeakE s 963)
    (hs : 2616 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m963


theorem threshold_m964 : epeakE 2619 964 < (1 + (8 / 3) * (2 / 3) ^ 964) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2619) = (((108 / 125 : ℝ)) ^ 128) ^ 20 * ((108 / 125 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2619) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2619 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 963) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 67 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 964) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 68 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 965) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 964) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 68 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m964 {s : ℕ} (hs : 2619 ≤ s) :
    epeakE s 964 < (1 + (8 / 3) * (2 / 3) ^ 964) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m964

theorem dc_neg_of_ge_m964 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 964)) / 16 + G / (64 * 3 ^ 964))
        + epeakE s 964)
    (hs : 2619 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m964


theorem threshold_m965 : epeakE 2622 965 < (1 + (8 / 3) * (2 / 3) ^ 965) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2622) = (((108 / 125 : ℝ)) ^ 128) ^ 20 * ((108 / 125 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2622) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2622 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 964) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 68 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 965) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 966) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 965) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m965 {s : ℕ} (hs : 2622 ≤ s) :
    epeakE s 965 < (1 + (8 / 3) * (2 / 3) ^ 965) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m965

theorem dc_neg_of_ge_m965 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 965)) / 16 + G / (64 * 3 ^ 965))
        + epeakE s 965)
    (hs : 2622 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m965


theorem threshold_m966 : epeakE 2624 966 < (1 + (8 / 3) * (2 / 3) ^ 966) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2624) = (((108 / 125 : ℝ)) ^ 128) ^ 20 * ((108 / 125 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2624) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2624 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 965) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 69 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 966) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 967) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 71 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 966) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m966 {s : ℕ} (hs : 2624 ≤ s) :
    epeakE s 966 < (1 + (8 / 3) * (2 / 3) ^ 966) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m966

theorem dc_neg_of_ge_m966 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 966)) / 16 + G / (64 * 3 ^ 966))
        + epeakE s 966)
    (hs : 2624 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m966


theorem threshold_m967 : epeakE 2627 967 < (1 + (8 / 3) * (2 / 3) ^ 967) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 2627) = (((108 / 125 : ℝ)) ^ 128) ^ 20 * ((108 / 125 : ℝ)) ^ 67 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2627) = (((2 / 3 : ℝ)) ^ 128) ^ 20 * ((2 / 3 : ℝ)) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2627 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show (((2 : ℝ)) ^ 966) = (((2 : ℝ)) ^ 128) ^ 7 * ((2 : ℝ)) ^ 70 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 967) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 71 by rw [← pow_mul, ← pow_add],
    show (((3 : ℝ)) ^ 968) = (((3 : ℝ)) ^ 128) ^ 7 * ((3 : ℝ)) ^ 72 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 967) = (((2 / 3 : ℝ)) ^ 128) ^ 7 * ((2 / 3 : ℝ)) ^ 71 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m967 {s : ℕ} (hs : 2627 ≤ s) :
    epeakE s 967 < (1 + (8 / 3) * (2 / 3) ^ 967) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m967

theorem dc_neg_of_ge_m967 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 967)) / 16 + G / (64 * 3 ^ 967))
        + epeakE s 967)
    (hs : 2627 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m967


end CollatzConjecture.EPeakDcThresholdsExt120
