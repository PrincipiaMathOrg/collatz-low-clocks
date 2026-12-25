import Collatz.Community.Ledger.EPeakDcThresholdsExt11

/- [lean-e] dc sign thresholds m=96..103 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt12

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m96 : epeakE 267 96 < (1 + (8 / 3) * (2 / 3) ^ 96) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 267) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 267) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (267 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m96 {s : ℕ} (hs : 267 ≤ s) :
    epeakE s 96 < (1 + (8 / 3) * (2 / 3) ^ 96) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m96

theorem dc_neg_of_ge_m96 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 96)) / 16 + G / (64 * 3 ^ 96))
        + epeakE s 96)
    (hs : 267 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m96

theorem threshold_m97 : epeakE 270 97 < (1 + (8 / 3) * (2 / 3) ^ 97) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 270) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 270) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (270 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m97 {s : ℕ} (hs : 270 ≤ s) :
    epeakE s 97 < (1 + (8 / 3) * (2 / 3) ^ 97) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m97

theorem dc_neg_of_ge_m97 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 97)) / 16 + G / (64 * 3 ^ 97))
        + epeakE s 97)
    (hs : 270 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m97

theorem threshold_m98 : epeakE 272 98 < (1 + (8 / 3) * (2 / 3) ^ 98) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 272) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 272) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (272 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m98 {s : ℕ} (hs : 272 ≤ s) :
    epeakE s 98 < (1 + (8 / 3) * (2 / 3) ^ 98) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m98

theorem dc_neg_of_ge_m98 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 98)) / 16 + G / (64 * 3 ^ 98))
        + epeakE s 98)
    (hs : 272 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m98

theorem threshold_m99 : epeakE 275 99 < (1 + (8 / 3) * (2 / 3) ^ 99) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 275) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 275) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (275 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m99 {s : ℕ} (hs : 275 ≤ s) :
    epeakE s 99 < (1 + (8 / 3) * (2 / 3) ^ 99) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m99

theorem dc_neg_of_ge_m99 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 99)) / 16 + G / (64 * 3 ^ 99))
        + epeakE s 99)
    (hs : 275 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m99

theorem threshold_m100 : epeakE 278 100 < (1 + (8 / 3) * (2 / 3) ^ 100) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 278) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 278) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (278 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m100 {s : ℕ} (hs : 278 ≤ s) :
    epeakE s 100 < (1 + (8 / 3) * (2 / 3) ^ 100) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m100

theorem dc_neg_of_ge_m100 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 100)) / 16 + G / (64 * 3 ^ 100))
        + epeakE s 100)
    (hs : 278 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m100

theorem threshold_m101 : epeakE 281 101 < (1 + (8 / 3) * (2 / 3) ^ 101) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 281) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 281) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (281 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m101 {s : ℕ} (hs : 281 ≤ s) :
    epeakE s 101 < (1 + (8 / 3) * (2 / 3) ^ 101) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m101

theorem dc_neg_of_ge_m101 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 101)) / 16 + G / (64 * 3 ^ 101))
        + epeakE s 101)
    (hs : 281 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m101

theorem threshold_m102 : epeakE 283 102 < (1 + (8 / 3) * (2 / 3) ^ 102) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 283) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 283) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (283 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m102 {s : ℕ} (hs : 283 ≤ s) :
    epeakE s 102 < (1 + (8 / 3) * (2 / 3) ^ 102) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m102

theorem dc_neg_of_ge_m102 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 102)) / 16 + G / (64 * 3 ^ 102))
        + epeakE s 102)
    (hs : 283 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m102

theorem threshold_m103 : epeakE 286 103 < (1 + (8 / 3) * (2 / 3) ^ 103) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 286) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 286) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (286 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m103 {s : ℕ} (hs : 286 ≤ s) :
    epeakE s 103 < (1 + (8 / 3) * (2 / 3) ^ 103) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m103

theorem dc_neg_of_ge_m103 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 103)) / 16 + G / (64 * 3 ^ 103))
        + epeakE s 103)
    (hs : 286 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m103

end CollatzConjecture.EPeakDcThresholdsExt12
