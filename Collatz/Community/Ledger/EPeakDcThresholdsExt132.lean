import Collatz.Community.Ledger.EPeakDcThresholdsExt129
/- [lean-e] dc sign thresholds m=1056..1063 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext129
(precedent Ext64 importing Ext62; statements unchanged); proof uses
only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt132

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1056 : epeakE 2868 1056 < (1 + (8 / 3) * (2 / 3) ^ 1056) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2868) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2868) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2868 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1055) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1056) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1057) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1056) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1056 {s : ℕ} (hs : 2868 ≤ s) :
    epeakE s 1056 < (1 + (8 / 3) * (2 / 3) ^ 1056) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1056

theorem dc_neg_of_ge_m1056 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1056)) / 16 + G / (64 * 3 ^ 1056))
        + epeakE s 1056)
    (hs : 2868 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1056

theorem threshold_m1057 : epeakE 2871 1057 < (1 + (8 / 3) * (2 / 3) ^ 1057) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2871) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2871) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2871 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1056) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1057) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1058) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1057) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1057 {s : ℕ} (hs : 2871 ≤ s) :
    epeakE s 1057 < (1 + (8 / 3) * (2 / 3) ^ 1057) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1057

theorem dc_neg_of_ge_m1057 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1057)) / 16 + G / (64 * 3 ^ 1057))
        + epeakE s 1057)
    (hs : 2871 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1057

theorem threshold_m1058 : epeakE 2874 1058 < (1 + (8 / 3) * (2 / 3) ^ 1058) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2874) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2874) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2874 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1057) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1058) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1059) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1058) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1058 {s : ℕ} (hs : 2874 ≤ s) :
    epeakE s 1058 < (1 + (8 / 3) * (2 / 3) ^ 1058) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1058

theorem dc_neg_of_ge_m1058 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1058)) / 16 + G / (64 * 3 ^ 1058))
        + epeakE s 1058)
    (hs : 2874 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1058

theorem threshold_m1059 : epeakE 2876 1059 < (1 + (8 / 3) * (2 / 3) ^ 1059) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2876) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2876) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2876 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1058) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1059) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1060) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1059) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1059 {s : ℕ} (hs : 2876 ≤ s) :
    epeakE s 1059 < (1 + (8 / 3) * (2 / 3) ^ 1059) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1059

theorem dc_neg_of_ge_m1059 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1059)) / 16 + G / (64 * 3 ^ 1059))
        + epeakE s 1059)
    (hs : 2876 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1059

theorem threshold_m1060 : epeakE 2879 1060 < (1 + (8 / 3) * (2 / 3) ^ 1060) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2879) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2879) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2879 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1059) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1060) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1061) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1060) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1060 {s : ℕ} (hs : 2879 ≤ s) :
    epeakE s 1060 < (1 + (8 / 3) * (2 / 3) ^ 1060) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1060

theorem dc_neg_of_ge_m1060 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1060)) / 16 + G / (64 * 3 ^ 1060))
        + epeakE s 1060)
    (hs : 2879 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1060

theorem threshold_m1061 : epeakE 2882 1061 < (1 + (8 / 3) * (2 / 3) ^ 1061) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2882) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2882) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2882 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1060) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1061) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1062) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1061) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1061 {s : ℕ} (hs : 2882 ≤ s) :
    epeakE s 1061 < (1 + (8 / 3) * (2 / 3) ^ 1061) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1061

theorem dc_neg_of_ge_m1061 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1061)) / 16 + G / (64 * 3 ^ 1061))
        + epeakE s 1061)
    (hs : 2882 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1061

theorem threshold_m1062 : epeakE 2884 1062 < (1 + (8 / 3) * (2 / 3) ^ 1062) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2884) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2884) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2884 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1061) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1062) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1063) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1062) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1062 {s : ℕ} (hs : 2884 ≤ s) :
    epeakE s 1062 < (1 + (8 / 3) * (2 / 3) ^ 1062) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1062

theorem dc_neg_of_ge_m1062 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1062)) / 16 + G / (64 * 3 ^ 1062))
        + epeakE s 1062)
    (hs : 2884 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1062

theorem threshold_m1063 : epeakE 2887 1063 < (1 + (8 / 3) * (2 / 3) ^ 1063) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2887) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2887) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2887 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1062) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1063) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1064) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1063) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1063 {s : ℕ} (hs : 2887 ≤ s) :
    epeakE s 1063 < (1 + (8 / 3) * (2 / 3) ^ 1063) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1063

theorem dc_neg_of_ge_m1063 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1063)) / 16 + G / (64 * 3 ^ 1063))
        + epeakE s 1063)
    (hs : 2887 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1063

end CollatzConjecture.EPeakDcThresholdsExt132
