import Collatz.Community.Ledger.EPeakDcThresholdsExt105

/- [lean-e] dc sign thresholds m=872..879 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt109

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m872 : epeakE 2370 872 < (1 + (8 / 3) * (2 / 3) ^ 872) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2370) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2370) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2370 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 871) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 872) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 873) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 872) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m872 {s : ℕ} (hs : 2370 ≤ s) :
    epeakE s 872 < (1 + (8 / 3) * (2 / 3) ^ 872) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m872

theorem dc_neg_of_ge_m872 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 872)) / 16 + G / (64 * 3 ^ 872))
        + epeakE s 872)
    (hs : 2370 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m872

theorem threshold_m873 : epeakE 2372 873 < (1 + (8 / 3) * (2 / 3) ^ 873) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2372) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2372) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2372 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 872) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 873) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 874) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 873) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m873 {s : ℕ} (hs : 2372 ≤ s) :
    epeakE s 873 < (1 + (8 / 3) * (2 / 3) ^ 873) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m873

theorem dc_neg_of_ge_m873 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 873)) / 16 + G / (64 * 3 ^ 873))
        + epeakE s 873)
    (hs : 2372 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m873

theorem threshold_m874 : epeakE 2375 874 < (1 + (8 / 3) * (2 / 3) ^ 874) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2375) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2375) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2375 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 873) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 874) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 875) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 874) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m874 {s : ℕ} (hs : 2375 ≤ s) :
    epeakE s 874 < (1 + (8 / 3) * (2 / 3) ^ 874) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m874

theorem dc_neg_of_ge_m874 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 874)) / 16 + G / (64 * 3 ^ 874))
        + epeakE s 874)
    (hs : 2375 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m874

theorem threshold_m875 : epeakE 2378 875 < (1 + (8 / 3) * (2 / 3) ^ 875) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2378) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2378) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2378 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 874) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 875) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 876) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 875) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m875 {s : ℕ} (hs : 2378 ≤ s) :
    epeakE s 875 < (1 + (8 / 3) * (2 / 3) ^ 875) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m875

theorem dc_neg_of_ge_m875 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 875)) / 16 + G / (64 * 3 ^ 875))
        + epeakE s 875)
    (hs : 2378 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m875

theorem threshold_m876 : epeakE 2380 876 < (1 + (8 / 3) * (2 / 3) ^ 876) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2380) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2380) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2380 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 875) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 876) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 877) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 876) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m876 {s : ℕ} (hs : 2380 ≤ s) :
    epeakE s 876 < (1 + (8 / 3) * (2 / 3) ^ 876) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m876

theorem dc_neg_of_ge_m876 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 876)) / 16 + G / (64 * 3 ^ 876))
        + epeakE s 876)
    (hs : 2380 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m876

theorem threshold_m877 : epeakE 2383 877 < (1 + (8 / 3) * (2 / 3) ^ 877) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2383) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2383) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2383 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 876) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 877) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 878) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 877) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m877 {s : ℕ} (hs : 2383 ≤ s) :
    epeakE s 877 < (1 + (8 / 3) * (2 / 3) ^ 877) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m877

theorem dc_neg_of_ge_m877 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 877)) / 16 + G / (64 * 3 ^ 877))
        + epeakE s 877)
    (hs : 2383 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m877

theorem threshold_m878 : epeakE 2386 878 < (1 + (8 / 3) * (2 / 3) ^ 878) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2386) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2386) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2386 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 877) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 878) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 879) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 878) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m878 {s : ℕ} (hs : 2386 ≤ s) :
    epeakE s 878 < (1 + (8 / 3) * (2 / 3) ^ 878) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m878

theorem dc_neg_of_ge_m878 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 878)) / 16 + G / (64 * 3 ^ 878))
        + epeakE s 878)
    (hs : 2386 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m878

theorem threshold_m879 : epeakE 2389 879 < (1 + (8 / 3) * (2 / 3) ^ 879) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2389) = ((108 / 125 : ℝ) ^ 128) ^ 18 * (108 / 125 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2389) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2389 + 2)) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 878) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 879) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 880) = ((3 : ℝ) ^ 128) ^ 6 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 879) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m879 {s : ℕ} (hs : 2389 ≤ s) :
    epeakE s 879 < (1 + (8 / 3) * (2 / 3) ^ 879) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m879

theorem dc_neg_of_ge_m879 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 879)) / 16 + G / (64 * 3 ^ 879))
        + epeakE s 879)
    (hs : 2389 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m879

end CollatzConjecture.EPeakDcThresholdsExt109
