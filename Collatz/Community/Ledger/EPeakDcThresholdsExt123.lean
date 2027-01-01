import Collatz.Community.Ledger.EPeakDcThresholdsExt116

-- dc thresholds m984..991, importing landed Ext116. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt123

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m984 : epeakE 2673 984 < (1 + (8 / 3) * (2 / 3) ^ 984) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2673) = ((((108 / 125 : ℝ))) ^ 128) ^ 20 * (((108 / 125 : ℝ))) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2673) = ((((2 / 3 : ℝ))) ^ 128) ^ 20 * (((2 / 3 : ℝ))) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2673 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 983) = ((((2 : ℝ))) ^ 128) ^ 7 * (((2 : ℝ))) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 984) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 985) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 984) = ((((2 / 3 : ℝ))) ^ 128) ^ 7 * (((2 / 3 : ℝ))) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m984 {s : ℕ} (hs : 2673 ≤ s) :
    epeakE s 984 < (1 + (8 / 3) * (2 / 3) ^ 984) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m984
theorem dc_neg_of_ge_m984 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 984)) / 16 + G / (64 * 3 ^ 984)) + epeakE s 984)
    (hs : 2673 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m984


theorem threshold_m985 : epeakE 2676 985 < (1 + (8 / 3) * (2 / 3) ^ 985) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2676) = ((((108 / 125 : ℝ))) ^ 128) ^ 20 * (((108 / 125 : ℝ))) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2676) = ((((2 / 3 : ℝ))) ^ 128) ^ 20 * (((2 / 3 : ℝ))) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2676 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 984) = ((((2 : ℝ))) ^ 128) ^ 7 * (((2 : ℝ))) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 985) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 986) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 985) = ((((2 / 3 : ℝ))) ^ 128) ^ 7 * (((2 / 3 : ℝ))) ^ 89 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m985 {s : ℕ} (hs : 2676 ≤ s) :
    epeakE s 985 < (1 + (8 / 3) * (2 / 3) ^ 985) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m985
theorem dc_neg_of_ge_m985 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 985)) / 16 + G / (64 * 3 ^ 985)) + epeakE s 985)
    (hs : 2676 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m985


theorem threshold_m986 : epeakE 2678 986 < (1 + (8 / 3) * (2 / 3) ^ 986) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2678) = ((((108 / 125 : ℝ))) ^ 128) ^ 20 * (((108 / 125 : ℝ))) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2678) = ((((2 / 3 : ℝ))) ^ 128) ^ 20 * (((2 / 3 : ℝ))) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2678 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 985) = ((((2 : ℝ))) ^ 128) ^ 7 * (((2 : ℝ))) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 986) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 987) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 986) = ((((2 / 3 : ℝ))) ^ 128) ^ 7 * (((2 / 3 : ℝ))) ^ 90 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m986 {s : ℕ} (hs : 2678 ≤ s) :
    epeakE s 986 < (1 + (8 / 3) * (2 / 3) ^ 986) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m986
theorem dc_neg_of_ge_m986 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 986)) / 16 + G / (64 * 3 ^ 986)) + epeakE s 986)
    (hs : 2678 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m986


theorem threshold_m987 : epeakE 2681 987 < (1 + (8 / 3) * (2 / 3) ^ 987) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2681) = ((((108 / 125 : ℝ))) ^ 128) ^ 20 * (((108 / 125 : ℝ))) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2681) = ((((2 / 3 : ℝ))) ^ 128) ^ 20 * (((2 / 3 : ℝ))) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2681 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 986) = ((((2 : ℝ))) ^ 128) ^ 7 * (((2 : ℝ))) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 987) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 988) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 987) = ((((2 / 3 : ℝ))) ^ 128) ^ 7 * (((2 / 3 : ℝ))) ^ 91 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m987 {s : ℕ} (hs : 2681 ≤ s) :
    epeakE s 987 < (1 + (8 / 3) * (2 / 3) ^ 987) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m987
theorem dc_neg_of_ge_m987 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 987)) / 16 + G / (64 * 3 ^ 987)) + epeakE s 987)
    (hs : 2681 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m987


theorem threshold_m988 : epeakE 2684 988 < (1 + (8 / 3) * (2 / 3) ^ 988) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2684) = ((((108 / 125 : ℝ))) ^ 128) ^ 20 * (((108 / 125 : ℝ))) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2684) = ((((2 / 3 : ℝ))) ^ 128) ^ 20 * (((2 / 3 : ℝ))) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2684 + 2)) = ((2 : ℝ) ^ 128) ^ 20 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 987) = ((((2 : ℝ))) ^ 128) ^ 7 * (((2 : ℝ))) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 988) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 989) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 988) = ((((2 / 3 : ℝ))) ^ 128) ^ 7 * (((2 / 3 : ℝ))) ^ 92 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m988 {s : ℕ} (hs : 2684 ≤ s) :
    epeakE s 988 < (1 + (8 / 3) * (2 / 3) ^ 988) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m988
theorem dc_neg_of_ge_m988 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 988)) / 16 + G / (64 * 3 ^ 988)) + epeakE s 988)
    (hs : 2684 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m988


theorem threshold_m989 : epeakE 2687 989 < (1 + (8 / 3) * (2 / 3) ^ 989) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2687) = ((((108 / 125 : ℝ))) ^ 128) ^ 20 * (((108 / 125 : ℝ))) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2687) = ((((2 / 3 : ℝ))) ^ 128) ^ 20 * (((2 / 3 : ℝ))) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2687 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 988) = ((((2 : ℝ))) ^ 128) ^ 7 * (((2 : ℝ))) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 989) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 990) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 989) = ((((2 / 3 : ℝ))) ^ 128) ^ 7 * (((2 / 3 : ℝ))) ^ 93 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m989 {s : ℕ} (hs : 2687 ≤ s) :
    epeakE s 989 < (1 + (8 / 3) * (2 / 3) ^ 989) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m989
theorem dc_neg_of_ge_m989 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 989)) / 16 + G / (64 * 3 ^ 989)) + epeakE s 989)
    (hs : 2687 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m989


theorem threshold_m990 : epeakE 2689 990 < (1 + (8 / 3) * (2 / 3) ^ 990) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2689) = ((((108 / 125 : ℝ))) ^ 128) ^ 21 * (((108 / 125 : ℝ))) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2689) = ((((2 / 3 : ℝ))) ^ 128) ^ 21 * (((2 / 3 : ℝ))) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2689 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 989) = ((((2 : ℝ))) ^ 128) ^ 7 * (((2 : ℝ))) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 990) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 991) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 990) = ((((2 / 3 : ℝ))) ^ 128) ^ 7 * (((2 / 3 : ℝ))) ^ 94 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m990 {s : ℕ} (hs : 2689 ≤ s) :
    epeakE s 990 < (1 + (8 / 3) * (2 / 3) ^ 990) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m990
theorem dc_neg_of_ge_m990 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 990)) / 16 + G / (64 * 3 ^ 990)) + epeakE s 990)
    (hs : 2689 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m990


theorem threshold_m991 : epeakE 2692 991 < (1 + (8 / 3) * (2 / 3) ^ 991) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 2692) = ((((108 / 125 : ℝ))) ^ 128) ^ 21 * (((108 / 125 : ℝ))) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2692) = ((((2 / 3 : ℝ))) ^ 128) ^ 21 * (((2 / 3 : ℝ))) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2692 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 990) = ((((2 : ℝ))) ^ 128) ^ 7 * (((2 : ℝ))) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 991) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 992) = ((((3 : ℝ))) ^ 128) ^ 7 * (((3 : ℝ))) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 991) = ((((2 / 3 : ℝ))) ^ 128) ^ 7 * (((2 / 3 : ℝ))) ^ 95 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m991 {s : ℕ} (hs : 2692 ≤ s) :
    epeakE s 991 < (1 + (8 / 3) * (2 / 3) ^ 991) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m991
theorem dc_neg_of_ge_m991 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 991)) / 16 + G / (64 * 3 ^ 991)) + epeakE s 991)
    (hs : 2692 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m991


end CollatzConjecture.EPeakDcThresholdsExt123
