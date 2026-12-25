import Collatz.Community.Ledger.EPeakDcThresholdsExt21

/- [lean-e] dc sign thresholds m=176..183 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt22

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m176 : epeakE 484 176 < (1 + (8 / 3) * (2 / 3) ^ 176) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 484) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 484) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (484 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m176 {s : ℕ} (hs : 484 ≤ s) :
    epeakE s 176 < (1 + (8 / 3) * (2 / 3) ^ 176) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m176

theorem dc_neg_of_ge_m176 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 176)) / 16 + G / (64 * 3 ^ 176))
        + epeakE s 176)
    (hs : 484 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m176

theorem threshold_m177 : epeakE 486 177 < (1 + (8 / 3) * (2 / 3) ^ 177) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 486) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 486) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (486 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m177 {s : ℕ} (hs : 486 ≤ s) :
    epeakE s 177 < (1 + (8 / 3) * (2 / 3) ^ 177) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m177

theorem dc_neg_of_ge_m177 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 177)) / 16 + G / (64 * 3 ^ 177))
        + epeakE s 177)
    (hs : 486 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m177

theorem threshold_m178 : epeakE 489 178 < (1 + (8 / 3) * (2 / 3) ^ 178) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 489) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 489) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (489 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m178 {s : ℕ} (hs : 489 ≤ s) :
    epeakE s 178 < (1 + (8 / 3) * (2 / 3) ^ 178) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m178

theorem dc_neg_of_ge_m178 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 178)) / 16 + G / (64 * 3 ^ 178))
        + epeakE s 178)
    (hs : 489 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m178

theorem threshold_m179 : epeakE 492 179 < (1 + (8 / 3) * (2 / 3) ^ 179) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 492) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 492) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (492 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m179 {s : ℕ} (hs : 492 ≤ s) :
    epeakE s 179 < (1 + (8 / 3) * (2 / 3) ^ 179) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m179

theorem dc_neg_of_ge_m179 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 179)) / 16 + G / (64 * 3 ^ 179))
        + epeakE s 179)
    (hs : 492 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m179

theorem threshold_m180 : epeakE 495 180 < (1 + (8 / 3) * (2 / 3) ^ 180) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 495) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 495) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (495 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m180 {s : ℕ} (hs : 495 ≤ s) :
    epeakE s 180 < (1 + (8 / 3) * (2 / 3) ^ 180) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m180

theorem dc_neg_of_ge_m180 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 180)) / 16 + G / (64 * 3 ^ 180))
        + epeakE s 180)
    (hs : 495 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m180

theorem threshold_m181 : epeakE 497 181 < (1 + (8 / 3) * (2 / 3) ^ 181) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 497) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 497) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (497 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m181 {s : ℕ} (hs : 497 ≤ s) :
    epeakE s 181 < (1 + (8 / 3) * (2 / 3) ^ 181) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m181

theorem dc_neg_of_ge_m181 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 181)) / 16 + G / (64 * 3 ^ 181))
        + epeakE s 181)
    (hs : 497 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m181

theorem threshold_m182 : epeakE 500 182 < (1 + (8 / 3) * (2 / 3) ^ 182) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 500) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 500) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (500 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m182 {s : ℕ} (hs : 500 ≤ s) :
    epeakE s 182 < (1 + (8 / 3) * (2 / 3) ^ 182) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m182

theorem dc_neg_of_ge_m182 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 182)) / 16 + G / (64 * 3 ^ 182))
        + epeakE s 182)
    (hs : 500 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m182

theorem threshold_m183 : epeakE 503 183 < (1 + (8 / 3) * (2 / 3) ^ 183) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 503) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 503) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (503 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m183 {s : ℕ} (hs : 503 ≤ s) :
    epeakE s 183 < (1 + (8 / 3) * (2 / 3) ^ 183) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m183

theorem dc_neg_of_ge_m183 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 183)) / 16 + G / (64 * 3 ^ 183))
        + epeakE s 183)
    (hs : 503 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m183

end CollatzConjecture.EPeakDcThresholdsExt22
