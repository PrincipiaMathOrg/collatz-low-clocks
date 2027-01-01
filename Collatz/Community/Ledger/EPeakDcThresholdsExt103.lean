import Collatz.Community.Ledger.EPeakDcThresholdsExt102

/- [lean-e] dc sign thresholds m=824..831 (minimal s1 exact-verified in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt103

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m824 : epeakE 2240 824 < (1 + (8 / 3) * (2 / 3) ^ 824) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2240) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2240) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2240 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 823) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 824) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 825) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 824) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m824 {s : ℕ} (hs : 2240 ≤ s) :
    epeakE s 824 < (1 + (8 / 3) * (2 / 3) ^ 824) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m824

theorem dc_neg_of_ge_m824 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 824)) / 16 + G / (64 * 3 ^ 824))
        + epeakE s 824)
    (hs : 2240 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m824

theorem threshold_m825 : epeakE 2242 825 < (1 + (8 / 3) * (2 / 3) ^ 825) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2242) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2242) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2242 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 824) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 825) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 826) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 825) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m825 {s : ℕ} (hs : 2242 ≤ s) :
    epeakE s 825 < (1 + (8 / 3) * (2 / 3) ^ 825) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m825

theorem dc_neg_of_ge_m825 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 825)) / 16 + G / (64 * 3 ^ 825))
        + epeakE s 825)
    (hs : 2242 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m825

theorem threshold_m826 : epeakE 2245 826 < (1 + (8 / 3) * (2 / 3) ^ 826) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2245) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2245) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2245 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 825) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 826) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 827) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 826) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m826 {s : ℕ} (hs : 2245 ≤ s) :
    epeakE s 826 < (1 + (8 / 3) * (2 / 3) ^ 826) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m826

theorem dc_neg_of_ge_m826 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 826)) / 16 + G / (64 * 3 ^ 826))
        + epeakE s 826)
    (hs : 2245 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m826

theorem threshold_m827 : epeakE 2248 827 < (1 + (8 / 3) * (2 / 3) ^ 827) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2248) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2248) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2248 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 826) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 827) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 828) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 827) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m827 {s : ℕ} (hs : 2248 ≤ s) :
    epeakE s 827 < (1 + (8 / 3) * (2 / 3) ^ 827) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m827

theorem dc_neg_of_ge_m827 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 827)) / 16 + G / (64 * 3 ^ 827))
        + epeakE s 827)
    (hs : 2248 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m827

theorem threshold_m828 : epeakE 2250 828 < (1 + (8 / 3) * (2 / 3) ^ 828) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2250) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2250) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2250 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 827) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 828) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 829) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 828) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m828 {s : ℕ} (hs : 2250 ≤ s) :
    epeakE s 828 < (1 + (8 / 3) * (2 / 3) ^ 828) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m828

theorem dc_neg_of_ge_m828 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 828)) / 16 + G / (64 * 3 ^ 828))
        + epeakE s 828)
    (hs : 2250 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m828

theorem threshold_m829 : epeakE 2253 829 < (1 + (8 / 3) * (2 / 3) ^ 829) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2253) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2253) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2253 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 828) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 829) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 830) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 829) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m829 {s : ℕ} (hs : 2253 ≤ s) :
    epeakE s 829 < (1 + (8 / 3) * (2 / 3) ^ 829) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m829

theorem dc_neg_of_ge_m829 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 829)) / 16 + G / (64 * 3 ^ 829))
        + epeakE s 829)
    (hs : 2253 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m829

theorem threshold_m830 : epeakE 2256 830 < (1 + (8 / 3) * (2 / 3) ^ 830) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2256) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2256) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2256 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 829) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 830) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 831) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 830) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m830 {s : ℕ} (hs : 2256 ≤ s) :
    epeakE s 830 < (1 + (8 / 3) * (2 / 3) ^ 830) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m830

theorem dc_neg_of_ge_m830 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 830)) / 16 + G / (64 * 3 ^ 830))
        + epeakE s 830)
    (hs : 2256 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m830

theorem threshold_m831 : epeakE 2258 831 < (1 + (8 / 3) * (2 / 3) ^ 831) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2258) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2258) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2258 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 830) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 831) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 832) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 831) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m831 {s : ℕ} (hs : 2258 ≤ s) :
    epeakE s 831 < (1 + (8 / 3) * (2 / 3) ^ 831) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m831

theorem dc_neg_of_ge_m831 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 831)) / 16 + G / (64 * 3 ^ 831))
        + epeakE s 831)
    (hs : 2258 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m831

end CollatzConjecture.EPeakDcThresholdsExt103
