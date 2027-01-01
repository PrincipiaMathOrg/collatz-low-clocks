import Collatz.Community.Ledger.EPeakDcThresholdsExt117

/- [lean-e] dc sign thresholds m=1000..1007 (minimal s1 as stated in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt125

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1000 : epeakE 2716 1000 < (1 + (8 / 3) * (2 / 3) ^ 1000) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2716) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2716) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2716 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 999) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1000) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1001) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1000) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1000 {s : ℕ} (hs : 2716 ≤ s) :
    epeakE s 1000 < (1 + (8 / 3) * (2 / 3) ^ 1000) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1000

theorem dc_neg_of_ge_m1000 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1000)) / 16 + G / (64 * 3 ^ 1000))
        + epeakE s 1000)
    (hs : 2716 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1000

theorem threshold_m1001 : epeakE 2719 1001 < (1 + (8 / 3) * (2 / 3) ^ 1001) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2719) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2719) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2719 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1000) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1001) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1002) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1001) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1001 {s : ℕ} (hs : 2719 ≤ s) :
    epeakE s 1001 < (1 + (8 / 3) * (2 / 3) ^ 1001) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1001

theorem dc_neg_of_ge_m1001 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1001)) / 16 + G / (64 * 3 ^ 1001))
        + epeakE s 1001)
    (hs : 2719 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1001

theorem threshold_m1002 : epeakE 2722 1002 < (1 + (8 / 3) * (2 / 3) ^ 1002) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2722) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2722) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2722 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1001) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1002) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1003) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1002) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1002 {s : ℕ} (hs : 2722 ≤ s) :
    epeakE s 1002 < (1 + (8 / 3) * (2 / 3) ^ 1002) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1002

theorem dc_neg_of_ge_m1002 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1002)) / 16 + G / (64 * 3 ^ 1002))
        + epeakE s 1002)
    (hs : 2722 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1002

theorem threshold_m1003 : epeakE 2725 1003 < (1 + (8 / 3) * (2 / 3) ^ 1003) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2725) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2725) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2725 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1002) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1003) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1004) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1003) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1003 {s : ℕ} (hs : 2725 ≤ s) :
    epeakE s 1003 < (1 + (8 / 3) * (2 / 3) ^ 1003) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1003

theorem dc_neg_of_ge_m1003 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1003)) / 16 + G / (64 * 3 ^ 1003))
        + epeakE s 1003)
    (hs : 2725 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1003

theorem threshold_m1004 : epeakE 2727 1004 < (1 + (8 / 3) * (2 / 3) ^ 1004) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2727) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2727) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2727 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1003) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1004) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1005) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1004) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1004 {s : ℕ} (hs : 2727 ≤ s) :
    epeakE s 1004 < (1 + (8 / 3) * (2 / 3) ^ 1004) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1004

theorem dc_neg_of_ge_m1004 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1004)) / 16 + G / (64 * 3 ^ 1004))
        + epeakE s 1004)
    (hs : 2727 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1004

theorem threshold_m1005 : epeakE 2730 1005 < (1 + (8 / 3) * (2 / 3) ^ 1005) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2730) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2730) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2730 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1004) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1005) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1006) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1005) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1005 {s : ℕ} (hs : 2730 ≤ s) :
    epeakE s 1005 < (1 + (8 / 3) * (2 / 3) ^ 1005) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1005

theorem dc_neg_of_ge_m1005 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1005)) / 16 + G / (64 * 3 ^ 1005))
        + epeakE s 1005)
    (hs : 2730 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1005

theorem threshold_m1006 : epeakE 2733 1006 < (1 + (8 / 3) * (2 / 3) ^ 1006) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2733) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2733) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2733 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1005) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1006) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1007) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1006) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1006 {s : ℕ} (hs : 2733 ≤ s) :
    epeakE s 1006 < (1 + (8 / 3) * (2 / 3) ^ 1006) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1006

theorem dc_neg_of_ge_m1006 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1006)) / 16 + G / (64 * 3 ^ 1006))
        + epeakE s 1006)
    (hs : 2733 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1006

theorem threshold_m1007 : epeakE 2735 1007 < (1 + (8 / 3) * (2 / 3) ^ 1007) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 2735) = ((108 / 125 : ℝ) ^ 128) ^ 21 * (108 / 125 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2735) = ((2 / 3 : ℝ) ^ 128) ^ 21 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (2735 + 2)) = ((2 : ℝ) ^ 128) ^ 21 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1006) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1007) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1008) = ((3 : ℝ) ^ 128) ^ 7 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1007) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1007 {s : ℕ} (hs : 2735 ≤ s) :
    epeakE s 1007 < (1 + (8 / 3) * (2 / 3) ^ 1007) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1007

theorem dc_neg_of_ge_m1007 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1007)) / 16 + G / (64 * 3 ^ 1007))
        + epeakE s 1007)
    (hs : 2735 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1007

end CollatzConjecture.EPeakDcThresholdsExt125
