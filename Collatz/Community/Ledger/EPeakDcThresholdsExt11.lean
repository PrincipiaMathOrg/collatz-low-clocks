import Collatz.Community.Ledger.EPeakDcThresholdsExt10

/- [lean-e] dc sign thresholds m=88..95 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt11

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m88 : epeakE 245 88 < (1 + (8 / 3) * (2 / 3) ^ 88) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m88 {s : ℕ} (hs : 245 ≤ s) :
    epeakE s 88 < (1 + (8 / 3) * (2 / 3) ^ 88) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m88

theorem dc_neg_of_ge_m88 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 88)) / 16 + G / (64 * 3 ^ 88))
        + epeakE s 88)
    (hs : 245 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m88

theorem threshold_m89 : epeakE 248 89 < (1 + (8 / 3) * (2 / 3) ^ 89) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m89 {s : ℕ} (hs : 248 ≤ s) :
    epeakE s 89 < (1 + (8 / 3) * (2 / 3) ^ 89) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m89

theorem dc_neg_of_ge_m89 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 89)) / 16 + G / (64 * 3 ^ 89))
        + epeakE s 89)
    (hs : 248 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m89

theorem threshold_m90 : epeakE 251 90 < (1 + (8 / 3) * (2 / 3) ^ 90) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m90 {s : ℕ} (hs : 251 ≤ s) :
    epeakE s 90 < (1 + (8 / 3) * (2 / 3) ^ 90) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m90

theorem dc_neg_of_ge_m90 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 90)) / 16 + G / (64 * 3 ^ 90))
        + epeakE s 90)
    (hs : 251 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m90

theorem threshold_m91 : epeakE 253 91 < (1 + (8 / 3) * (2 / 3) ^ 91) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m91 {s : ℕ} (hs : 253 ≤ s) :
    epeakE s 91 < (1 + (8 / 3) * (2 / 3) ^ 91) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m91

theorem dc_neg_of_ge_m91 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 91)) / 16 + G / (64 * 3 ^ 91))
        + epeakE s 91)
    (hs : 253 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m91

theorem threshold_m92 : epeakE 256 92 < (1 + (8 / 3) * (2 / 3) ^ 92) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 256) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 256) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (256 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m92 {s : ℕ} (hs : 256 ≤ s) :
    epeakE s 92 < (1 + (8 / 3) * (2 / 3) ^ 92) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m92

theorem dc_neg_of_ge_m92 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 92)) / 16 + G / (64 * 3 ^ 92))
        + epeakE s 92)
    (hs : 256 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m92

theorem threshold_m93 : epeakE 259 93 < (1 + (8 / 3) * (2 / 3) ^ 93) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 259) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 259) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (259 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m93 {s : ℕ} (hs : 259 ≤ s) :
    epeakE s 93 < (1 + (8 / 3) * (2 / 3) ^ 93) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m93

theorem dc_neg_of_ge_m93 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 93)) / 16 + G / (64 * 3 ^ 93))
        + epeakE s 93)
    (hs : 259 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m93

theorem threshold_m94 : epeakE 262 94 < (1 + (8 / 3) * (2 / 3) ^ 94) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 262) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 262) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (262 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m94 {s : ℕ} (hs : 262 ≤ s) :
    epeakE s 94 < (1 + (8 / 3) * (2 / 3) ^ 94) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m94

theorem dc_neg_of_ge_m94 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 94)) / 16 + G / (64 * 3 ^ 94))
        + epeakE s 94)
    (hs : 262 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m94

theorem threshold_m95 : epeakE 264 95 < (1 + (8 / 3) * (2 / 3) ^ 95) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 264) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 264) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (264 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m95 {s : ℕ} (hs : 264 ≤ s) :
    epeakE s 95 < (1 + (8 / 3) * (2 / 3) ^ 95) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m95

theorem dc_neg_of_ge_m95 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 95)) / 16 + G / (64 * 3 ^ 95))
        + epeakE s 95)
    (hs : 264 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m95

end CollatzConjecture.EPeakDcThresholdsExt11
