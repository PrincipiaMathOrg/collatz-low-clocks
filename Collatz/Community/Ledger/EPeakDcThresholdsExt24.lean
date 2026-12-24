import Collatz.Community.Ledger.EPeakDcThresholdsExt23

/- [lean-e] dc sign thresholds m=192..199 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt24

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m192 : epeakE 527 192 < (1 + (8 / 3) * (2 / 3) ^ 192) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 527) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 527) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (527 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m192 {s : ℕ} (hs : 527 ≤ s) :
    epeakE s 192 < (1 + (8 / 3) * (2 / 3) ^ 192) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m192

theorem dc_neg_of_ge_m192 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 192)) / 16 + G / (64 * 3 ^ 192))
        + epeakE s 192)
    (hs : 527 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m192

theorem threshold_m193 : epeakE 530 193 < (1 + (8 / 3) * (2 / 3) ^ 193) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 530) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 530) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (530 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m193 {s : ℕ} (hs : 530 ≤ s) :
    epeakE s 193 < (1 + (8 / 3) * (2 / 3) ^ 193) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m193

theorem dc_neg_of_ge_m193 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 193)) / 16 + G / (64 * 3 ^ 193))
        + epeakE s 193)
    (hs : 530 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m193

theorem threshold_m194 : epeakE 533 194 < (1 + (8 / 3) * (2 / 3) ^ 194) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 533) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 533) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (533 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m194 {s : ℕ} (hs : 533 ≤ s) :
    epeakE s 194 < (1 + (8 / 3) * (2 / 3) ^ 194) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m194

theorem dc_neg_of_ge_m194 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 194)) / 16 + G / (64 * 3 ^ 194))
        + epeakE s 194)
    (hs : 533 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m194

theorem threshold_m195 : epeakE 535 195 < (1 + (8 / 3) * (2 / 3) ^ 195) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 535) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 535) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (535 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m195 {s : ℕ} (hs : 535 ≤ s) :
    epeakE s 195 < (1 + (8 / 3) * (2 / 3) ^ 195) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m195

theorem dc_neg_of_ge_m195 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 195)) / 16 + G / (64 * 3 ^ 195))
        + epeakE s 195)
    (hs : 535 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m195

theorem threshold_m196 : epeakE 538 196 < (1 + (8 / 3) * (2 / 3) ^ 196) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 538) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 538) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (538 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m196 {s : ℕ} (hs : 538 ≤ s) :
    epeakE s 196 < (1 + (8 / 3) * (2 / 3) ^ 196) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m196

theorem dc_neg_of_ge_m196 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 196)) / 16 + G / (64 * 3 ^ 196))
        + epeakE s 196)
    (hs : 538 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m196

theorem threshold_m197 : epeakE 541 197 < (1 + (8 / 3) * (2 / 3) ^ 197) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 541) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 541) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (541 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m197 {s : ℕ} (hs : 541 ≤ s) :
    epeakE s 197 < (1 + (8 / 3) * (2 / 3) ^ 197) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m197

theorem dc_neg_of_ge_m197 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 197)) / 16 + G / (64 * 3 ^ 197))
        + epeakE s 197)
    (hs : 541 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m197

theorem threshold_m198 : epeakE 543 198 < (1 + (8 / 3) * (2 / 3) ^ 198) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 543) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 543) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (543 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m198 {s : ℕ} (hs : 543 ≤ s) :
    epeakE s 198 < (1 + (8 / 3) * (2 / 3) ^ 198) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m198

theorem dc_neg_of_ge_m198 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 198)) / 16 + G / (64 * 3 ^ 198))
        + epeakE s 198)
    (hs : 543 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m198

theorem threshold_m199 : epeakE 546 199 < (1 + (8 / 3) * (2 / 3) ^ 199) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 546) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 546) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (546 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m199 {s : ℕ} (hs : 546 ≤ s) :
    epeakE s 199 < (1 + (8 / 3) * (2 / 3) ^ 199) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m199

theorem dc_neg_of_ge_m199 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 199)) / 16 + G / (64 * 3 ^ 199))
        + epeakE s 199)
    (hs : 546 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m199

end CollatzConjecture.EPeakDcThresholdsExt24
