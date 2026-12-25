import Collatz.Community.Ledger.EPeakDcThresholdsExt28

/- [lean-e] dc sign thresholds m=232..239 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt29

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m232 : epeakE 635 232 < (1 + (8 / 3) * (2 / 3) ^ 232) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 635) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 635) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (635 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m232 {s : ℕ} (hs : 635 ≤ s) :
    epeakE s 232 < (1 + (8 / 3) * (2 / 3) ^ 232) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m232

theorem dc_neg_of_ge_m232 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 232)) / 16 + G / (64 * 3 ^ 232))
        + epeakE s 232)
    (hs : 635 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m232

theorem threshold_m233 : epeakE 638 233 < (1 + (8 / 3) * (2 / 3) ^ 233) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 638) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 638) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (638 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 128 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m233 {s : ℕ} (hs : 638 ≤ s) :
    epeakE s 233 < (1 + (8 / 3) * (2 / 3) ^ 233) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m233

theorem dc_neg_of_ge_m233 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 233)) / 16 + G / (64 * 3 ^ 233))
        + epeakE s 233)
    (hs : 638 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m233

theorem threshold_m234 : epeakE 641 234 < (1 + (8 / 3) * (2 / 3) ^ 234) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 641) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 641) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (641 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m234 {s : ℕ} (hs : 641 ≤ s) :
    epeakE s 234 < (1 + (8 / 3) * (2 / 3) ^ 234) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m234

theorem dc_neg_of_ge_m234 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 234)) / 16 + G / (64 * 3 ^ 234))
        + epeakE s 234)
    (hs : 641 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m234

theorem threshold_m235 : epeakE 644 235 < (1 + (8 / 3) * (2 / 3) ^ 235) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 644) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 644) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (644 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m235 {s : ℕ} (hs : 644 ≤ s) :
    epeakE s 235 < (1 + (8 / 3) * (2 / 3) ^ 235) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m235

theorem dc_neg_of_ge_m235 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 235)) / 16 + G / (64 * 3 ^ 235))
        + epeakE s 235)
    (hs : 644 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m235

theorem threshold_m236 : epeakE 646 236 < (1 + (8 / 3) * (2 / 3) ^ 236) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 646) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 646) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (646 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m236 {s : ℕ} (hs : 646 ≤ s) :
    epeakE s 236 < (1 + (8 / 3) * (2 / 3) ^ 236) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m236

theorem dc_neg_of_ge_m236 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 236)) / 16 + G / (64 * 3 ^ 236))
        + epeakE s 236)
    (hs : 646 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m236

theorem threshold_m237 : epeakE 649 237 < (1 + (8 / 3) * (2 / 3) ^ 237) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 649) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 649) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (649 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m237 {s : ℕ} (hs : 649 ≤ s) :
    epeakE s 237 < (1 + (8 / 3) * (2 / 3) ^ 237) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m237

theorem dc_neg_of_ge_m237 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 237)) / 16 + G / (64 * 3 ^ 237))
        + epeakE s 237)
    (hs : 649 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m237

theorem threshold_m238 : epeakE 652 238 < (1 + (8 / 3) * (2 / 3) ^ 238) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 652) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 652) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (652 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m238 {s : ℕ} (hs : 652 ≤ s) :
    epeakE s 238 < (1 + (8 / 3) * (2 / 3) ^ 238) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m238

theorem dc_neg_of_ge_m238 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 238)) / 16 + G / (64 * 3 ^ 238))
        + epeakE s 238)
    (hs : 652 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m238

theorem threshold_m239 : epeakE 654 239 < (1 + (8 / 3) * (2 / 3) ^ 239) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 654) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 654) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (654 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m239 {s : ℕ} (hs : 654 ≤ s) :
    epeakE s 239 < (1 + (8 / 3) * (2 / 3) ^ 239) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m239

theorem dc_neg_of_ge_m239 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 239)) / 16 + G / (64 * 3 ^ 239))
        + epeakE s 239)
    (hs : 654 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m239

end CollatzConjecture.EPeakDcThresholdsExt29
