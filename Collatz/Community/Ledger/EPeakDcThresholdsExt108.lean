import Collatz.Community.Ledger.EPeakDcThresholdsExt107

/- [lean-e] dc sign thresholds m=864..871 (minimal s1 exact-verified in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt108

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m864 : epeakE 2348 864 < (1 + (8 / 3) * (2 / 3) ^ 864) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2348) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2348) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2348 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 863) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 864) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 865) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 864) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m864 {s : ℕ} (hs : 2348 ≤ s) :
    epeakE s 864 < (1 + (8 / 3) * (2 / 3) ^ 864) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m864

theorem dc_neg_of_ge_m864 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 864)) / 16 + G / (64 * 3 ^ 864))
        + epeakE s 864)
    (hs : 2348 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m864

theorem threshold_m865 : epeakE 2351 865 < (1 + (8 / 3) * (2 / 3) ^ 865) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2351) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2351) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2351 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 864) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 865) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 866) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 865) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m865 {s : ℕ} (hs : 2351 ≤ s) :
    epeakE s 865 < (1 + (8 / 3) * (2 / 3) ^ 865) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m865

theorem dc_neg_of_ge_m865 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 865)) / 16 + G / (64 * 3 ^ 865))
        + epeakE s 865)
    (hs : 2351 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m865

theorem threshold_m866 : epeakE 2353 866 < (1 + (8 / 3) * (2 / 3) ^ 866) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2353) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2353) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2353 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 865) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 866) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 867) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 866) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m866 {s : ℕ} (hs : 2353 ≤ s) :
    epeakE s 866 < (1 + (8 / 3) * (2 / 3) ^ 866) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m866

theorem dc_neg_of_ge_m866 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 866)) / 16 + G / (64 * 3 ^ 866))
        + epeakE s 866)
    (hs : 2353 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m866

theorem threshold_m867 : epeakE 2356 867 < (1 + (8 / 3) * (2 / 3) ^ 867) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2356) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2356) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2356 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 866) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 867) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 868) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 867) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m867 {s : ℕ} (hs : 2356 ≤ s) :
    epeakE s 867 < (1 + (8 / 3) * (2 / 3) ^ 867) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m867

theorem dc_neg_of_ge_m867 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 867)) / 16 + G / (64 * 3 ^ 867))
        + epeakE s 867)
    (hs : 2356 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m867

theorem threshold_m868 : epeakE 2359 868 < (1 + (8 / 3) * (2 / 3) ^ 868) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2359) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2359) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2359 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 867) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 868) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 869) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 868) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m868 {s : ℕ} (hs : 2359 ≤ s) :
    epeakE s 868 < (1 + (8 / 3) * (2 / 3) ^ 868) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m868

theorem dc_neg_of_ge_m868 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 868)) / 16 + G / (64 * 3 ^ 868))
        + epeakE s 868)
    (hs : 2359 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m868

theorem threshold_m869 : epeakE 2361 869 < (1 + (8 / 3) * (2 / 3) ^ 869) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2361) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2361) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2361 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 868) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 869) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 870) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 869) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m869 {s : ℕ} (hs : 2361 ≤ s) :
    epeakE s 869 < (1 + (8 / 3) * (2 / 3) ^ 869) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m869

theorem dc_neg_of_ge_m869 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 869)) / 16 + G / (64 * 3 ^ 869))
        + epeakE s 869)
    (hs : 2361 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m869

theorem threshold_m870 : epeakE 2364 870 < (1 + (8 / 3) * (2 / 3) ^ 870) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2364) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2364) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2364 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 869) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 870) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 871) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 870) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m870 {s : ℕ} (hs : 2364 ≤ s) :
    epeakE s 870 < (1 + (8 / 3) * (2 / 3) ^ 870) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m870

theorem dc_neg_of_ge_m870 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 870)) / 16 + G / (64 * 3 ^ 870))
        + epeakE s 870)
    (hs : 2364 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m870

theorem threshold_m871 : epeakE 2367 871 < (1 + (8 / 3) * (2 / 3) ^ 871) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2367) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2367) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2367 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 870) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 871) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 872) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 871) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m871 {s : ℕ} (hs : 2367 ≤ s) :
    epeakE s 871 < (1 + (8 / 3) * (2 / 3) ^ 871) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m871

theorem dc_neg_of_ge_m871 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 871)) / 16 + G / (64 * 3 ^ 871))
        + epeakE s 871)
    (hs : 2367 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m871

end CollatzConjecture.EPeakDcThresholdsExt108
