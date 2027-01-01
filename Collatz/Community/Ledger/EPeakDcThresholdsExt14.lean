import Collatz.Community.Ledger.EPeakDcThresholdsExt12

/- [lean-e] dc sign thresholds m=112..119 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports Ext12 (Ext13 m=104..111
held separately, not yet landed). B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt14

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m112 : epeakE 310 112 < (1 + (8 / 3) * (2 / 3) ^ 112) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 310) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 310) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (310 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m112 {s : ℕ} (hs : 310 ≤ s) :
    epeakE s 112 < (1 + (8 / 3) * (2 / 3) ^ 112) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m112

theorem dc_neg_of_ge_m112 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 112)) / 16 + G / (64 * 3 ^ 112))
        + epeakE s 112)
    (hs : 310 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m112

theorem threshold_m113 : epeakE 313 113 < (1 + (8 / 3) * (2 / 3) ^ 113) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 313) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 313) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (313 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m113 {s : ℕ} (hs : 313 ≤ s) :
    epeakE s 113 < (1 + (8 / 3) * (2 / 3) ^ 113) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m113

theorem dc_neg_of_ge_m113 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 113)) / 16 + G / (64 * 3 ^ 113))
        + epeakE s 113)
    (hs : 313 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m113

theorem threshold_m114 : epeakE 316 114 < (1 + (8 / 3) * (2 / 3) ^ 114) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 316) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 316) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (316 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m114 {s : ℕ} (hs : 316 ≤ s) :
    epeakE s 114 < (1 + (8 / 3) * (2 / 3) ^ 114) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m114

theorem dc_neg_of_ge_m114 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 114)) / 16 + G / (64 * 3 ^ 114))
        + epeakE s 114)
    (hs : 316 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m114

theorem threshold_m115 : epeakE 318 115 < (1 + (8 / 3) * (2 / 3) ^ 115) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 318) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 318) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (318 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m115 {s : ℕ} (hs : 318 ≤ s) :
    epeakE s 115 < (1 + (8 / 3) * (2 / 3) ^ 115) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m115

theorem dc_neg_of_ge_m115 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 115)) / 16 + G / (64 * 3 ^ 115))
        + epeakE s 115)
    (hs : 318 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m115

theorem threshold_m116 : epeakE 321 116 < (1 + (8 / 3) * (2 / 3) ^ 116) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 321) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 321) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (321 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m116 {s : ℕ} (hs : 321 ≤ s) :
    epeakE s 116 < (1 + (8 / 3) * (2 / 3) ^ 116) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m116

theorem dc_neg_of_ge_m116 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 116)) / 16 + G / (64 * 3 ^ 116))
        + epeakE s 116)
    (hs : 321 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m116

theorem threshold_m117 : epeakE 324 117 < (1 + (8 / 3) * (2 / 3) ^ 117) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 324) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 324) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (324 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m117 {s : ℕ} (hs : 324 ≤ s) :
    epeakE s 117 < (1 + (8 / 3) * (2 / 3) ^ 117) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m117

theorem dc_neg_of_ge_m117 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 117)) / 16 + G / (64 * 3 ^ 117))
        + epeakE s 117)
    (hs : 324 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m117

theorem threshold_m118 : epeakE 327 118 < (1 + (8 / 3) * (2 / 3) ^ 118) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 327) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 327) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (327 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m118 {s : ℕ} (hs : 327 ≤ s) :
    epeakE s 118 < (1 + (8 / 3) * (2 / 3) ^ 118) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m118

theorem dc_neg_of_ge_m118 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 118)) / 16 + G / (64 * 3 ^ 118))
        + epeakE s 118)
    (hs : 327 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m118

theorem threshold_m119 : epeakE 329 119 < (1 + (8 / 3) * (2 / 3) ^ 119) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 329) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 329) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (329 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m119 {s : ℕ} (hs : 329 ≤ s) :
    epeakE s 119 < (1 + (8 / 3) * (2 / 3) ^ 119) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m119

theorem dc_neg_of_ge_m119 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 119)) / 16 + G / (64 * 3 ^ 119))
        + epeakE s 119)
    (hs : 329 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m119

end CollatzConjecture.EPeakDcThresholdsExt14
