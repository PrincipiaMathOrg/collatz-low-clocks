import Collatz.Community.Ledger.EPeakDcThresholdsExt125

/- [lean-e] dc sign thresholds m=1072..1079 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt134

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1072 : epeakE 2911 1072 < (1 + (8 / 3) * (2 / 3) ^ 1072) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2911) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2911) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2911 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1071) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1072) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1073) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1072) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1072 {s : ℕ} (hs : 2911 ≤ s) :
    epeakE s 1072 < (1 + (8 / 3) * (2 / 3) ^ 1072) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1072

theorem dc_neg_of_ge_m1072 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1072)) / 16 + G / (64 * 3 ^ 1072))
        + epeakE s 1072)
    (hs : 2911 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1072

theorem threshold_m1073 : epeakE 2914 1073 < (1 + (8 / 3) * (2 / 3) ^ 1073) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2914) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2914) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2914 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1072) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1073) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1074) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1073) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1073 {s : ℕ} (hs : 2914 ≤ s) :
    epeakE s 1073 < (1 + (8 / 3) * (2 / 3) ^ 1073) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1073

theorem dc_neg_of_ge_m1073 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1073)) / 16 + G / (64 * 3 ^ 1073))
        + epeakE s 1073)
    (hs : 2914 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1073

theorem threshold_m1074 : epeakE 2917 1074 < (1 + (8 / 3) * (2 / 3) ^ 1074) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2917) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2917) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2917 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1073) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1074) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1075) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1074) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1074 {s : ℕ} (hs : 2917 ≤ s) :
    epeakE s 1074 < (1 + (8 / 3) * (2 / 3) ^ 1074) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1074

theorem dc_neg_of_ge_m1074 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1074)) / 16 + G / (64 * 3 ^ 1074))
        + epeakE s 1074)
    (hs : 2917 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1074

theorem threshold_m1075 : epeakE 2920 1075 < (1 + (8 / 3) * (2 / 3) ^ 1075) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2920) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2920) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2920 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1074) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1075) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1076) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1075) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1075 {s : ℕ} (hs : 2920 ≤ s) :
    epeakE s 1075 < (1 + (8 / 3) * (2 / 3) ^ 1075) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1075

theorem dc_neg_of_ge_m1075 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1075)) / 16 + G / (64 * 3 ^ 1075))
        + epeakE s 1075)
    (hs : 2920 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1075

theorem threshold_m1076 : epeakE 2922 1076 < (1 + (8 / 3) * (2 / 3) ^ 1076) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2922) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2922) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2922 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1075) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1076) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1077) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1076) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1076 {s : ℕ} (hs : 2922 ≤ s) :
    epeakE s 1076 < (1 + (8 / 3) * (2 / 3) ^ 1076) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1076

theorem dc_neg_of_ge_m1076 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1076)) / 16 + G / (64 * 3 ^ 1076))
        + epeakE s 1076)
    (hs : 2922 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1076

theorem threshold_m1077 : epeakE 2925 1077 < (1 + (8 / 3) * (2 / 3) ^ 1077) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2925) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2925) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2925 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1076) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1077) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1078) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1077) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1077 {s : ℕ} (hs : 2925 ≤ s) :
    epeakE s 1077 < (1 + (8 / 3) * (2 / 3) ^ 1077) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1077

theorem dc_neg_of_ge_m1077 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1077)) / 16 + G / (64 * 3 ^ 1077))
        + epeakE s 1077)
    (hs : 2925 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1077

theorem threshold_m1078 : epeakE 2928 1078 < (1 + (8 / 3) * (2 / 3) ^ 1078) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2928) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2928) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2928 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1077) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1078) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1079) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1078) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1078 {s : ℕ} (hs : 2928 ≤ s) :
    epeakE s 1078 < (1 + (8 / 3) * (2 / 3) ^ 1078) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1078

theorem dc_neg_of_ge_m1078 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1078)) / 16 + G / (64 * 3 ^ 1078))
        + epeakE s 1078)
    (hs : 2928 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1078

theorem threshold_m1079 : epeakE 2930 1079 < (1 + (8 / 3) * (2 / 3) ^ 1079) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2930) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2930) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2930 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1078) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1079) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1080) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1079) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1079 {s : ℕ} (hs : 2930 ≤ s) :
    epeakE s 1079 < (1 + (8 / 3) * (2 / 3) ^ 1079) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1079

theorem dc_neg_of_ge_m1079 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1079)) / 16 + G / (64 * 3 ^ 1079))
        + epeakE s 1079)
    (hs : 2930 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1079

end CollatzConjecture.EPeakDcThresholdsExt134
