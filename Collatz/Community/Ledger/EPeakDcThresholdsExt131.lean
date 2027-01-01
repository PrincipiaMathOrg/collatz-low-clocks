import Collatz.Community.Ledger.EPeakDcThresholdsExt129

/- [lean-e] dc sign thresholds m=1048..1055 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext130 held by tcejvan19 unlanded at claim time, imports landed Ext129 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt131

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1048 : epeakE 2846 1048 < (1 + (8 / 3) * (2 / 3) ^ 1048) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2846) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2846) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2846 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1047) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1048) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1049) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1048) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1048 {s : ℕ} (hs : 2846 ≤ s) :
    epeakE s 1048 < (1 + (8 / 3) * (2 / 3) ^ 1048) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1048

theorem dc_neg_of_ge_m1048 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1048)) / 16 + G / (64 * 3 ^ 1048))
        + epeakE s 1048)
    (hs : 2846 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1048

theorem threshold_m1049 : epeakE 2849 1049 < (1 + (8 / 3) * (2 / 3) ^ 1049) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2849) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2849) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2849 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1048) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1049) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1050) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1049) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1049 {s : ℕ} (hs : 2849 ≤ s) :
    epeakE s 1049 < (1 + (8 / 3) * (2 / 3) ^ 1049) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1049

theorem dc_neg_of_ge_m1049 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1049)) / 16 + G / (64 * 3 ^ 1049))
        + epeakE s 1049)
    (hs : 2849 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1049

theorem threshold_m1050 : epeakE 2852 1050 < (1 + (8 / 3) * (2 / 3) ^ 1050) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2852) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2852) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2852 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1049) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1050) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1051) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1050) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1050 {s : ℕ} (hs : 2852 ≤ s) :
    epeakE s 1050 < (1 + (8 / 3) * (2 / 3) ^ 1050) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1050

theorem dc_neg_of_ge_m1050 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1050)) / 16 + G / (64 * 3 ^ 1050))
        + epeakE s 1050)
    (hs : 2852 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1050

theorem threshold_m1051 : epeakE 2855 1051 < (1 + (8 / 3) * (2 / 3) ^ 1051) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2855) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2855) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2855 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1050) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1051) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1052) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1051) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1051 {s : ℕ} (hs : 2855 ≤ s) :
    epeakE s 1051 < (1 + (8 / 3) * (2 / 3) ^ 1051) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1051

theorem dc_neg_of_ge_m1051 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1051)) / 16 + G / (64 * 3 ^ 1051))
        + epeakE s 1051)
    (hs : 2855 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1051

theorem threshold_m1052 : epeakE 2857 1052 < (1 + (8 / 3) * (2 / 3) ^ 1052) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2857) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2857) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2857 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1051) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1052) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1053) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1052) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1052 {s : ℕ} (hs : 2857 ≤ s) :
    epeakE s 1052 < (1 + (8 / 3) * (2 / 3) ^ 1052) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1052

theorem dc_neg_of_ge_m1052 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1052)) / 16 + G / (64 * 3 ^ 1052))
        + epeakE s 1052)
    (hs : 2857 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1052

theorem threshold_m1053 : epeakE 2860 1053 < (1 + (8 / 3) * (2 / 3) ^ 1053) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2860) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2860) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2860 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1052) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1053) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1054) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1053) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1053 {s : ℕ} (hs : 2860 ≤ s) :
    epeakE s 1053 < (1 + (8 / 3) * (2 / 3) ^ 1053) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1053

theorem dc_neg_of_ge_m1053 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1053)) / 16 + G / (64 * 3 ^ 1053))
        + epeakE s 1053)
    (hs : 2860 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1053

theorem threshold_m1054 : epeakE 2863 1054 < (1 + (8 / 3) * (2 / 3) ^ 1054) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2863) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2863) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2863 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1053) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1054) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1055) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1054) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1054 {s : ℕ} (hs : 2863 ≤ s) :
    epeakE s 1054 < (1 + (8 / 3) * (2 / 3) ^ 1054) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1054

theorem dc_neg_of_ge_m1054 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1054)) / 16 + G / (64 * 3 ^ 1054))
        + epeakE s 1054)
    (hs : 2863 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1054

theorem threshold_m1055 : epeakE 2865 1055 < (1 + (8 / 3) * (2 / 3) ^ 1055) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2865) = ((108 / 125 : ℝ) ^ 128) ^ 22 * (108 / 125 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2865) = ((2 / 3 : ℝ) ^ 128) ^ 22 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2865 + 2)) = ((2 : ℝ) ^ 128) ^ 22 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1054) = ((2 : ℝ) ^ 128) ^ 8 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1055) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1056) = ((3 : ℝ) ^ 128) ^ 8 * (3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1055) = ((2 / 3 : ℝ) ^ 128) ^ 8 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1055 {s : ℕ} (hs : 2865 ≤ s) :
    epeakE s 1055 < (1 + (8 / 3) * (2 / 3) ^ 1055) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1055

theorem dc_neg_of_ge_m1055 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1055)) / 16 + G / (64 * 3 ^ 1055))
        + epeakE s 1055)
    (hs : 2865 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1055

end CollatzConjecture.EPeakDcThresholdsExt131
