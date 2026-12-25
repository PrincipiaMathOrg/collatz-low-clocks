import Collatz.Community.Ledger.EPeakDcThresholdsExt24

/- [lean-e] dc sign thresholds m=200..207 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt25

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m200 : epeakE 549 200 < (1 + (8 / 3) * (2 / 3) ^ 200) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 549) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 549) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (549 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m200 {s : ℕ} (hs : 549 ≤ s) :
    epeakE s 200 < (1 + (8 / 3) * (2 / 3) ^ 200) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m200

theorem dc_neg_of_ge_m200 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 200)) / 16 + G / (64 * 3 ^ 200))
        + epeakE s 200)
    (hs : 549 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m200

theorem threshold_m201 : epeakE 552 201 < (1 + (8 / 3) * (2 / 3) ^ 201) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 552) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 552) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (552 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m201 {s : ℕ} (hs : 552 ≤ s) :
    epeakE s 201 < (1 + (8 / 3) * (2 / 3) ^ 201) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m201

theorem dc_neg_of_ge_m201 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 201)) / 16 + G / (64 * 3 ^ 201))
        + epeakE s 201)
    (hs : 552 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m201

theorem threshold_m202 : epeakE 554 202 < (1 + (8 / 3) * (2 / 3) ^ 202) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 554) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 554) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (554 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m202 {s : ℕ} (hs : 554 ≤ s) :
    epeakE s 202 < (1 + (8 / 3) * (2 / 3) ^ 202) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m202

theorem dc_neg_of_ge_m202 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 202)) / 16 + G / (64 * 3 ^ 202))
        + epeakE s 202)
    (hs : 554 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m202

theorem threshold_m203 : epeakE 557 203 < (1 + (8 / 3) * (2 / 3) ^ 203) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 557) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 557) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (557 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m203 {s : ℕ} (hs : 557 ≤ s) :
    epeakE s 203 < (1 + (8 / 3) * (2 / 3) ^ 203) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m203

theorem dc_neg_of_ge_m203 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 203)) / 16 + G / (64 * 3 ^ 203))
        + epeakE s 203)
    (hs : 557 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m203

theorem threshold_m204 : epeakE 560 204 < (1 + (8 / 3) * (2 / 3) ^ 204) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 560) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 560) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (560 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m204 {s : ℕ} (hs : 560 ≤ s) :
    epeakE s 204 < (1 + (8 / 3) * (2 / 3) ^ 204) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m204

theorem dc_neg_of_ge_m204 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 204)) / 16 + G / (64 * 3 ^ 204))
        + epeakE s 204)
    (hs : 560 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m204

theorem threshold_m205 : epeakE 562 205 < (1 + (8 / 3) * (2 / 3) ^ 205) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 562) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 562) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (562 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m205 {s : ℕ} (hs : 562 ≤ s) :
    epeakE s 205 < (1 + (8 / 3) * (2 / 3) ^ 205) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m205

theorem dc_neg_of_ge_m205 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 205)) / 16 + G / (64 * 3 ^ 205))
        + epeakE s 205)
    (hs : 562 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m205

theorem threshold_m206 : epeakE 565 206 < (1 + (8 / 3) * (2 / 3) ^ 206) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 565) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 565) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (565 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m206 {s : ℕ} (hs : 565 ≤ s) :
    epeakE s 206 < (1 + (8 / 3) * (2 / 3) ^ 206) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m206

theorem dc_neg_of_ge_m206 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 206)) / 16 + G / (64 * 3 ^ 206))
        + epeakE s 206)
    (hs : 565 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m206

theorem threshold_m207 : epeakE 568 207 < (1 + (8 / 3) * (2 / 3) ^ 207) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 568) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 568) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (568 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m207 {s : ℕ} (hs : 568 ≤ s) :
    epeakE s 207 < (1 + (8 / 3) * (2 / 3) ^ 207) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m207

theorem dc_neg_of_ge_m207 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 207)) / 16 + G / (64 * 3 ^ 207))
        + epeakE s 207)
    (hs : 568 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m207

end CollatzConjecture.EPeakDcThresholdsExt25
