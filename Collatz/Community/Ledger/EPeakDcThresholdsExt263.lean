import Collatz.Community.Ledger.EPeakDcThresholdsExt255

-- dc thresholds, importing landed Ext255. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt263

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2104 : epeakE 5708 2104 < (1 + (8 / 3) * (2 / 3) ^ 2104) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5708) = ((((108 / 125 : ℝ))) ^ 128) ^ 44 * (((108 / 125 : ℝ))) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5708) = ((((2 / 3 : ℝ))) ^ 128) ^ 44 * (((2 / 3 : ℝ))) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5708 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2103) = ((((2 : ℝ))) ^ 128) ^ 16 * (((2 : ℝ))) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2104) = ((((3 : ℝ))) ^ 128) ^ 16 * (((3 : ℝ))) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2105) = ((((3 : ℝ))) ^ 128) ^ 16 * (((3 : ℝ))) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2104) = ((((2 / 3 : ℝ))) ^ 128) ^ 16 * (((2 / 3 : ℝ))) ^ 56 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2104 {s : ℕ} (hs : 5708 ≤ s) :
    epeakE s 2104 < (1 + (8 / 3) * (2 / 3) ^ 2104) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2104
theorem dc_neg_of_ge_m2104 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2104)) / 16 + G / (64 * 3 ^ 2104)) + epeakE s 2104)
    (hs : 5708 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2104


theorem threshold_m2105 : epeakE 5710 2105 < (1 + (8 / 3) * (2 / 3) ^ 2105) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5710) = ((((108 / 125 : ℝ))) ^ 128) ^ 44 * (((108 / 125 : ℝ))) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5710) = ((((2 / 3 : ℝ))) ^ 128) ^ 44 * (((2 / 3 : ℝ))) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5710 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2104) = ((((2 : ℝ))) ^ 128) ^ 16 * (((2 : ℝ))) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2105) = ((((3 : ℝ))) ^ 128) ^ 16 * (((3 : ℝ))) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2106) = ((((3 : ℝ))) ^ 128) ^ 16 * (((3 : ℝ))) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2105) = ((((2 / 3 : ℝ))) ^ 128) ^ 16 * (((2 / 3 : ℝ))) ^ 57 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2105 {s : ℕ} (hs : 5710 ≤ s) :
    epeakE s 2105 < (1 + (8 / 3) * (2 / 3) ^ 2105) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2105
theorem dc_neg_of_ge_m2105 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2105)) / 16 + G / (64 * 3 ^ 2105)) + epeakE s 2105)
    (hs : 5710 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2105


theorem threshold_m2106 : epeakE 5713 2106 < (1 + (8 / 3) * (2 / 3) ^ 2106) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5713) = ((((108 / 125 : ℝ))) ^ 128) ^ 44 * (((108 / 125 : ℝ))) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5713) = ((((2 / 3 : ℝ))) ^ 128) ^ 44 * (((2 / 3 : ℝ))) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5713 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2105) = ((((2 : ℝ))) ^ 128) ^ 16 * (((2 : ℝ))) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2106) = ((((3 : ℝ))) ^ 128) ^ 16 * (((3 : ℝ))) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2107) = ((((3 : ℝ))) ^ 128) ^ 16 * (((3 : ℝ))) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2106) = ((((2 / 3 : ℝ))) ^ 128) ^ 16 * (((2 / 3 : ℝ))) ^ 58 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2106 {s : ℕ} (hs : 5713 ≤ s) :
    epeakE s 2106 < (1 + (8 / 3) * (2 / 3) ^ 2106) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2106
theorem dc_neg_of_ge_m2106 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2106)) / 16 + G / (64 * 3 ^ 2106)) + epeakE s 2106)
    (hs : 5713 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2106


theorem threshold_m2107 : epeakE 5716 2107 < (1 + (8 / 3) * (2 / 3) ^ 2107) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5716) = ((((108 / 125 : ℝ))) ^ 128) ^ 44 * (((108 / 125 : ℝ))) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5716) = ((((2 / 3 : ℝ))) ^ 128) ^ 44 * (((2 / 3 : ℝ))) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5716 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2106) = ((((2 : ℝ))) ^ 128) ^ 16 * (((2 : ℝ))) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2107) = ((((3 : ℝ))) ^ 128) ^ 16 * (((3 : ℝ))) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2108) = ((((3 : ℝ))) ^ 128) ^ 16 * (((3 : ℝ))) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2107) = ((((2 / 3 : ℝ))) ^ 128) ^ 16 * (((2 / 3 : ℝ))) ^ 59 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2107 {s : ℕ} (hs : 5716 ≤ s) :
    epeakE s 2107 < (1 + (8 / 3) * (2 / 3) ^ 2107) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2107
theorem dc_neg_of_ge_m2107 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2107)) / 16 + G / (64 * 3 ^ 2107)) + epeakE s 2107)
    (hs : 5716 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2107


theorem threshold_m2108 : epeakE 5719 2108 < (1 + (8 / 3) * (2 / 3) ^ 2108) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5719) = ((((108 / 125 : ℝ))) ^ 128) ^ 44 * (((108 / 125 : ℝ))) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5719) = ((((2 / 3 : ℝ))) ^ 128) ^ 44 * (((2 / 3 : ℝ))) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5719 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2107) = ((((2 : ℝ))) ^ 128) ^ 16 * (((2 : ℝ))) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2108) = ((((3 : ℝ))) ^ 128) ^ 16 * (((3 : ℝ))) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2109) = ((((3 : ℝ))) ^ 128) ^ 16 * (((3 : ℝ))) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2108) = ((((2 / 3 : ℝ))) ^ 128) ^ 16 * (((2 / 3 : ℝ))) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2108 {s : ℕ} (hs : 5719 ≤ s) :
    epeakE s 2108 < (1 + (8 / 3) * (2 / 3) ^ 2108) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2108
theorem dc_neg_of_ge_m2108 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2108)) / 16 + G / (64 * 3 ^ 2108)) + epeakE s 2108)
    (hs : 5719 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2108


theorem threshold_m2109 : epeakE 5721 2109 < (1 + (8 / 3) * (2 / 3) ^ 2109) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5721) = ((((108 / 125 : ℝ))) ^ 128) ^ 44 * (((108 / 125 : ℝ))) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5721) = ((((2 / 3 : ℝ))) ^ 128) ^ 44 * (((2 / 3 : ℝ))) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5721 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2108) = ((((2 : ℝ))) ^ 128) ^ 16 * (((2 : ℝ))) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2109) = ((((3 : ℝ))) ^ 128) ^ 16 * (((3 : ℝ))) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2110) = ((((3 : ℝ))) ^ 128) ^ 16 * (((3 : ℝ))) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2109) = ((((2 / 3 : ℝ))) ^ 128) ^ 16 * (((2 / 3 : ℝ))) ^ 61 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2109 {s : ℕ} (hs : 5721 ≤ s) :
    epeakE s 2109 < (1 + (8 / 3) * (2 / 3) ^ 2109) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2109
theorem dc_neg_of_ge_m2109 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2109)) / 16 + G / (64 * 3 ^ 2109)) + epeakE s 2109)
    (hs : 5721 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2109


theorem threshold_m2110 : epeakE 5724 2110 < (1 + (8 / 3) * (2 / 3) ^ 2110) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5724) = ((((108 / 125 : ℝ))) ^ 128) ^ 44 * (((108 / 125 : ℝ))) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5724) = ((((2 / 3 : ℝ))) ^ 128) ^ 44 * (((2 / 3 : ℝ))) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5724 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2109) = ((((2 : ℝ))) ^ 128) ^ 16 * (((2 : ℝ))) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2110) = ((((3 : ℝ))) ^ 128) ^ 16 * (((3 : ℝ))) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2111) = ((((3 : ℝ))) ^ 128) ^ 16 * (((3 : ℝ))) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2110) = ((((2 / 3 : ℝ))) ^ 128) ^ 16 * (((2 / 3 : ℝ))) ^ 62 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2110 {s : ℕ} (hs : 5724 ≤ s) :
    epeakE s 2110 < (1 + (8 / 3) * (2 / 3) ^ 2110) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2110
theorem dc_neg_of_ge_m2110 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2110)) / 16 + G / (64 * 3 ^ 2110)) + epeakE s 2110)
    (hs : 5724 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2110


theorem threshold_m2111 : epeakE 5727 2111 < (1 + (8 / 3) * (2 / 3) ^ 2111) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 5727) = ((((108 / 125 : ℝ))) ^ 128) ^ 44 * (((108 / 125 : ℝ))) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 5727) = ((((2 / 3 : ℝ))) ^ 128) ^ 44 * (((2 / 3 : ℝ))) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5727 + 2)) = ((2 : ℝ) ^ 128) ^ 44 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 2110) = ((((2 : ℝ))) ^ 128) ^ 16 * (((2 : ℝ))) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2111) = ((((3 : ℝ))) ^ 128) ^ 16 * (((3 : ℝ))) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 2112) = ((((3 : ℝ))) ^ 128) ^ 16 * (((3 : ℝ))) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 2111) = ((((2 / 3 : ℝ))) ^ 128) ^ 16 * (((2 / 3 : ℝ))) ^ 63 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m2111 {s : ℕ} (hs : 5727 ≤ s) :
    epeakE s 2111 < (1 + (8 / 3) * (2 / 3) ^ 2111) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2111
theorem dc_neg_of_ge_m2111 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2111)) / 16 + G / (64 * 3 ^ 2111)) + epeakE s 2111)
    (hs : 5727 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2111


end CollatzConjecture.EPeakDcThresholdsExt263
