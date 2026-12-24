import Collatz.Community.Ledger.EPeakDcThresholdsExt132

/- [lean-e] dc sign thresholds m=1064..1071 (minimal s1 exact-verified in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt133

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1064 : epeakE 2890 1064 < (1 + (8 / 3) * (2 / 3) ^ 1064) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2890) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2890) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2890 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1063) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1064) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1065) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1064) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1064 {s : ℕ} (hs : 2890 ≤ s) :
    epeakE s 1064 < (1 + (8 / 3) * (2 / 3) ^ 1064) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1064

theorem dc_neg_of_ge_m1064 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1064)) / 16 + G / (64 * 3 ^ 1064))
        + epeakE s 1064)
    (hs : 2890 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1064

theorem threshold_m1065 : epeakE 2893 1065 < (1 + (8 / 3) * (2 / 3) ^ 1065) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2893) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2893) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2893 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1064) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1065) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1066) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1065) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1065 {s : ℕ} (hs : 2893 ≤ s) :
    epeakE s 1065 < (1 + (8 / 3) * (2 / 3) ^ 1065) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1065

theorem dc_neg_of_ge_m1065 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1065)) / 16 + G / (64 * 3 ^ 1065))
        + epeakE s 1065)
    (hs : 2893 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1065

theorem threshold_m1066 : epeakE 2895 1066 < (1 + (8 / 3) * (2 / 3) ^ 1066) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2895) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2895) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2895 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1065) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1066) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1067) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1066) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1066 {s : ℕ} (hs : 2895 ≤ s) :
    epeakE s 1066 < (1 + (8 / 3) * (2 / 3) ^ 1066) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1066

theorem dc_neg_of_ge_m1066 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1066)) / 16 + G / (64 * 3 ^ 1066))
        + epeakE s 1066)
    (hs : 2895 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1066

theorem threshold_m1067 : epeakE 2898 1067 < (1 + (8 / 3) * (2 / 3) ^ 1067) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2898) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2898) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2898 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1066) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1067) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1068) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1067) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1067 {s : ℕ} (hs : 2898 ≤ s) :
    epeakE s 1067 < (1 + (8 / 3) * (2 / 3) ^ 1067) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1067

theorem dc_neg_of_ge_m1067 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1067)) / 16 + G / (64 * 3 ^ 1067))
        + epeakE s 1067)
    (hs : 2898 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1067

theorem threshold_m1068 : epeakE 2901 1068 < (1 + (8 / 3) * (2 / 3) ^ 1068) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2901) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2901) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2901 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1067) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1068) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1069) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1068) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1068 {s : ℕ} (hs : 2901 ≤ s) :
    epeakE s 1068 < (1 + (8 / 3) * (2 / 3) ^ 1068) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1068

theorem dc_neg_of_ge_m1068 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1068)) / 16 + G / (64 * 3 ^ 1068))
        + epeakE s 1068)
    (hs : 2901 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1068

theorem threshold_m1069 : epeakE 2903 1069 < (1 + (8 / 3) * (2 / 3) ^ 1069) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2903) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2903) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2903 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1068) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1069) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1070) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1069) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1069 {s : ℕ} (hs : 2903 ≤ s) :
    epeakE s 1069 < (1 + (8 / 3) * (2 / 3) ^ 1069) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1069

theorem dc_neg_of_ge_m1069 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1069)) / 16 + G / (64 * 3 ^ 1069))
        + epeakE s 1069)
    (hs : 2903 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1069

theorem threshold_m1070 : epeakE 2906 1070 < (1 + (8 / 3) * (2 / 3) ^ 1070) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2906) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2906) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2906 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1069) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1070) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1071) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1070) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1070 {s : ℕ} (hs : 2906 ≤ s) :
    epeakE s 1070 < (1 + (8 / 3) * (2 / 3) ^ 1070) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1070

theorem dc_neg_of_ge_m1070 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1070)) / 16 + G / (64 * 3 ^ 1070))
        + epeakE s 1070)
    (hs : 2906 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1070

theorem threshold_m1071 : epeakE 2909 1071 < (1 + (8 / 3) * (2 / 3) ^ 1071) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2909) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2909) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2909 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1070) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1071) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1072) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1071) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1071 {s : ℕ} (hs : 2909 ≤ s) :
    epeakE s 1071 < (1 + (8 / 3) * (2 / 3) ^ 1071) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1071

theorem dc_neg_of_ge_m1071 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1071)) / 16 + G / (64 * 3 ^ 1071))
        + epeakE s 1071)
    (hs : 2909 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1071

end CollatzConjecture.EPeakDcThresholdsExt133
