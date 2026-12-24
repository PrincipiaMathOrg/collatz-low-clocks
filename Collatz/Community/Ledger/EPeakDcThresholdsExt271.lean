import Collatz.Community.Ledger.EPeakDcThresholdsExt249

/- [lean-e] dc sign thresholds m=2168..2175 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt249; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt271

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2168 : epeakE 5881 2168 < (1 + (8 / 3) * (2 / 3) ^ 2168) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5881) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5881) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5881 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2167) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2168) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2169) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2168) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2168 {s : ℕ} (hs : 5881 ≤ s) :
    epeakE s 2168 < (1 + (8 / 3) * (2 / 3) ^ 2168) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2168

theorem dc_neg_of_ge_m2168 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2168)) / 16 + G / (64 * 3 ^ 2168))
        + epeakE s 2168)
    (hs : 5881 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2168

theorem threshold_m2169 : epeakE 5884 2169 < (1 + (8 / 3) * (2 / 3) ^ 2169) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5884) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5884) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5884 + 2)) = ((2 : ℝ) ^ 128) ^ 45 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2168) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2169) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2170) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2169) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2169 {s : ℕ} (hs : 5884 ≤ s) :
    epeakE s 2169 < (1 + (8 / 3) * (2 / 3) ^ 2169) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2169

theorem dc_neg_of_ge_m2169 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2169)) / 16 + G / (64 * 3 ^ 2169))
        + epeakE s 2169)
    (hs : 5884 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2169

theorem threshold_m2170 : epeakE 5887 2170 < (1 + (8 / 3) * (2 / 3) ^ 2170) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5887) = ((108 / 125 : ℝ) ^ 128) ^ 45 * (108 / 125 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5887) = ((2 / 3 : ℝ) ^ 128) ^ 45 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5887 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2169) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2170) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2171) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2170) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2170 {s : ℕ} (hs : 5887 ≤ s) :
    epeakE s 2170 < (1 + (8 / 3) * (2 / 3) ^ 2170) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2170

theorem dc_neg_of_ge_m2170 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2170)) / 16 + G / (64 * 3 ^ 2170))
        + epeakE s 2170)
    (hs : 5887 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2170

theorem threshold_m2171 : epeakE 5889 2171 < (1 + (8 / 3) * (2 / 3) ^ 2171) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5889) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5889) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5889 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2170) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2171) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2172) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2171) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2171 {s : ℕ} (hs : 5889 ≤ s) :
    epeakE s 2171 < (1 + (8 / 3) * (2 / 3) ^ 2171) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2171

theorem dc_neg_of_ge_m2171 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2171)) / 16 + G / (64 * 3 ^ 2171))
        + epeakE s 2171)
    (hs : 5889 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2171

theorem threshold_m2172 : epeakE 5892 2172 < (1 + (8 / 3) * (2 / 3) ^ 2172) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5892) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5892) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5892 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2171) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2172) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2173) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2172) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2172 {s : ℕ} (hs : 5892 ≤ s) :
    epeakE s 2172 < (1 + (8 / 3) * (2 / 3) ^ 2172) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2172

theorem dc_neg_of_ge_m2172 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2172)) / 16 + G / (64 * 3 ^ 2172))
        + epeakE s 2172)
    (hs : 5892 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2172

theorem threshold_m2173 : epeakE 5895 2173 < (1 + (8 / 3) * (2 / 3) ^ 2173) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5895) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5895) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5895 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2172) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2173) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2174) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2173) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2173 {s : ℕ} (hs : 5895 ≤ s) :
    epeakE s 2173 < (1 + (8 / 3) * (2 / 3) ^ 2173) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2173

theorem dc_neg_of_ge_m2173 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2173)) / 16 + G / (64 * 3 ^ 2173))
        + epeakE s 2173)
    (hs : 5895 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2173

theorem threshold_m2174 : epeakE 5897 2174 < (1 + (8 / 3) * (2 / 3) ^ 2174) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5897) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5897) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5897 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2173) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2174) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2175) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2174) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2174 {s : ℕ} (hs : 5897 ≤ s) :
    epeakE s 2174 < (1 + (8 / 3) * (2 / 3) ^ 2174) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2174

theorem dc_neg_of_ge_m2174 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2174)) / 16 + G / (64 * 3 ^ 2174))
        + epeakE s 2174)
    (hs : 5897 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2174

theorem threshold_m2175 : epeakE 5900 2175 < (1 + (8 / 3) * (2 / 3) ^ 2175) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5900) = ((108 / 125 : ℝ) ^ 128) ^ 46 * (108 / 125 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5900) = ((2 / 3 : ℝ) ^ 128) ^ 46 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5900 + 2)) = ((2 : ℝ) ^ 128) ^ 46 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2174) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2175) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2176) = ((3 : ℝ) ^ 128) ^ 17 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2175) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2175 {s : ℕ} (hs : 5900 ≤ s) :
    epeakE s 2175 < (1 + (8 / 3) * (2 / 3) ^ 2175) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2175

theorem dc_neg_of_ge_m2175 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2175)) / 16 + G / (64 * 3 ^ 2175))
        + epeakE s 2175)
    (hs : 5900 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2175

end CollatzConjecture.EPeakDcThresholdsExt271
