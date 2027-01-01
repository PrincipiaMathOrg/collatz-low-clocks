import Collatz.Community.Ledger.EPeakDcThresholdsExt118

/- [lean-e] dc sign thresholds m=992..999 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext119-123 held by tcejvan19 unlanded at claim time, imports landed Ext118 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt124

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m992 : epeakE 2695 992 < (1 + (8 / 3) * (2 / 3) ^ 992) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2695) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2695) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2695 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 991) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 992) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 993) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 992) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m992 {s : ℕ} (hs : 2695 ≤ s) :
    epeakE s 992 < (1 + (8 / 3) * (2 / 3) ^ 992) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m992

theorem dc_neg_of_ge_m992 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 992)) / 16 + G / (64 * 3 ^ 992))
        + epeakE s 992)
    (hs : 2695 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m992

theorem threshold_m993 : epeakE 2697 993 < (1 + (8 / 3) * (2 / 3) ^ 993) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2697) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2697) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2697 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 992) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 993) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 994) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 993) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m993 {s : ℕ} (hs : 2697 ≤ s) :
    epeakE s 993 < (1 + (8 / 3) * (2 / 3) ^ 993) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m993

theorem dc_neg_of_ge_m993 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 993)) / 16 + G / (64 * 3 ^ 993))
        + epeakE s 993)
    (hs : 2697 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m993

theorem threshold_m994 : epeakE 2700 994 < (1 + (8 / 3) * (2 / 3) ^ 994) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2700) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2700) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2700 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 993) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 994) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 995) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 994) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m994 {s : ℕ} (hs : 2700 ≤ s) :
    epeakE s 994 < (1 + (8 / 3) * (2 / 3) ^ 994) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m994

theorem dc_neg_of_ge_m994 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 994)) / 16 + G / (64 * 3 ^ 994))
        + epeakE s 994)
    (hs : 2700 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m994

theorem threshold_m995 : epeakE 2703 995 < (1 + (8 / 3) * (2 / 3) ^ 995) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2703) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2703) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2703 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 994) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 995) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 996) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 995) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m995 {s : ℕ} (hs : 2703 ≤ s) :
    epeakE s 995 < (1 + (8 / 3) * (2 / 3) ^ 995) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m995

theorem dc_neg_of_ge_m995 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 995)) / 16 + G / (64 * 3 ^ 995))
        + epeakE s 995)
    (hs : 2703 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m995

theorem threshold_m996 : epeakE 2706 996 < (1 + (8 / 3) * (2 / 3) ^ 996) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2706) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2706) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2706 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 995) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 996) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 997) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 996) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m996 {s : ℕ} (hs : 2706 ≤ s) :
    epeakE s 996 < (1 + (8 / 3) * (2 / 3) ^ 996) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m996

theorem dc_neg_of_ge_m996 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 996)) / 16 + G / (64 * 3 ^ 996))
        + epeakE s 996)
    (hs : 2706 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m996

theorem threshold_m997 : epeakE 2708 997 < (1 + (8 / 3) * (2 / 3) ^ 997) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2708) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2708) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2708 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 996) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 997) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 998) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 997) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m997 {s : ℕ} (hs : 2708 ≤ s) :
    epeakE s 997 < (1 + (8 / 3) * (2 / 3) ^ 997) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m997

theorem dc_neg_of_ge_m997 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 997)) / 16 + G / (64 * 3 ^ 997))
        + epeakE s 997)
    (hs : 2708 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m997

theorem threshold_m998 : epeakE 2711 998 < (1 + (8 / 3) * (2 / 3) ^ 998) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2711) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2711) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2711 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 997) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 998) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 999) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 998) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m998 {s : ℕ} (hs : 2711 ≤ s) :
    epeakE s 998 < (1 + (8 / 3) * (2 / 3) ^ 998) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m998

theorem dc_neg_of_ge_m998 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 998)) / 16 + G / (64 * 3 ^ 998))
        + epeakE s 998)
    (hs : 2711 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m998

theorem threshold_m999 : epeakE 2714 999 < (1 + (8 / 3) * (2 / 3) ^ 999) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2714) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2714) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2714 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 998) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 999) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1000) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 999) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m999 {s : ℕ} (hs : 2714 ≤ s) :
    epeakE s 999 < (1 + (8 / 3) * (2 / 3) ^ 999) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m999

theorem dc_neg_of_ge_m999 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 999)) / 16 + G / (64 * 3 ^ 999))
        + epeakE s 999)
    (hs : 2714 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m999

end CollatzConjecture.EPeakDcThresholdsExt124
