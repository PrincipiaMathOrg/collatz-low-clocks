import Collatz.Community.Ledger.EPeakDcThresholdsExt104

/- [lean-e] dc sign thresholds m=840..847 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt105

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m840 : epeakE 2283 840 < (1 + (8 / 3) * (2 / 3) ^ 840) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2283) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2283) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2283 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 839) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 840) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 841) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 840) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m840 {s : ℕ} (hs : 2283 ≤ s) :
    epeakE s 840 < (1 + (8 / 3) * (2 / 3) ^ 840) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m840

theorem dc_neg_of_ge_m840 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 840)) / 16 + G / (64 * 3 ^ 840))
        + epeakE s 840)
    (hs : 2283 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m840

theorem threshold_m841 : epeakE 2286 841 < (1 + (8 / 3) * (2 / 3) ^ 841) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2286) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2286) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2286 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 840) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 841) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 842) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 841) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m841 {s : ℕ} (hs : 2286 ≤ s) :
    epeakE s 841 < (1 + (8 / 3) * (2 / 3) ^ 841) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m841

theorem dc_neg_of_ge_m841 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 841)) / 16 + G / (64 * 3 ^ 841))
        + epeakE s 841)
    (hs : 2286 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m841

theorem threshold_m842 : epeakE 2288 842 < (1 + (8 / 3) * (2 / 3) ^ 842) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2288) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2288) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2288 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 841) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 842) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 843) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 842) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m842 {s : ℕ} (hs : 2288 ≤ s) :
    epeakE s 842 < (1 + (8 / 3) * (2 / 3) ^ 842) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m842

theorem dc_neg_of_ge_m842 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 842)) / 16 + G / (64 * 3 ^ 842))
        + epeakE s 842)
    (hs : 2288 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m842

theorem threshold_m843 : epeakE 2291 843 < (1 + (8 / 3) * (2 / 3) ^ 843) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2291) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2291) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2291 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 842) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 843) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 844) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 843) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m843 {s : ℕ} (hs : 2291 ≤ s) :
    epeakE s 843 < (1 + (8 / 3) * (2 / 3) ^ 843) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m843

theorem dc_neg_of_ge_m843 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 843)) / 16 + G / (64 * 3 ^ 843))
        + epeakE s 843)
    (hs : 2291 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m843

theorem threshold_m844 : epeakE 2294 844 < (1 + (8 / 3) * (2 / 3) ^ 844) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2294) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2294) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2294 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 843) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 844) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 845) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 844) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m844 {s : ℕ} (hs : 2294 ≤ s) :
    epeakE s 844 < (1 + (8 / 3) * (2 / 3) ^ 844) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m844

theorem dc_neg_of_ge_m844 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 844)) / 16 + G / (64 * 3 ^ 844))
        + epeakE s 844)
    (hs : 2294 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m844

theorem threshold_m845 : epeakE 2296 845 < (1 + (8 / 3) * (2 / 3) ^ 845) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2296) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2296) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2296 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 844) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 845) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 846) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 845) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m845 {s : ℕ} (hs : 2296 ≤ s) :
    epeakE s 845 < (1 + (8 / 3) * (2 / 3) ^ 845) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m845

theorem dc_neg_of_ge_m845 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 845)) / 16 + G / (64 * 3 ^ 845))
        + epeakE s 845)
    (hs : 2296 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m845

theorem threshold_m846 : epeakE 2299 846 < (1 + (8 / 3) * (2 / 3) ^ 846) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2299) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2299) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2299 + 2)) = ((2 : ℝ) ^ 128) ^ 17 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 845) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 846) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 847) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 846) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m846 {s : ℕ} (hs : 2299 ≤ s) :
    epeakE s 846 < (1 + (8 / 3) * (2 / 3) ^ 846) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m846

theorem dc_neg_of_ge_m846 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 846)) / 16 + G / (64 * 3 ^ 846))
        + epeakE s 846)
    (hs : 2299 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m846

theorem threshold_m847 : epeakE 2302 847 < (1 + (8 / 3) * (2 / 3) ^ 847) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2302) = ((108 / 125 : ℝ) ^ 128) ^ 17 * (108 / 125 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2302) = ((2 / 3 : ℝ) ^ 128) ^ 17 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2302 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 846) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 847) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 848) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 847) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m847 {s : ℕ} (hs : 2302 ≤ s) :
    epeakE s 847 < (1 + (8 / 3) * (2 / 3) ^ 847) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m847

theorem dc_neg_of_ge_m847 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 847)) / 16 + G / (64 * 3 ^ 847))
        + epeakE s 847)
    (hs : 2302 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m847

end CollatzConjecture.EPeakDcThresholdsExt105
