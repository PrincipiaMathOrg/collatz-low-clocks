import Collatz.Community.Ledger.EPeakDcThresholdsExt25

/- [lean-e] dc sign thresholds m=208..215 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. BACKUP draft do-not-submit until
Ext24 landed and part delegated. B-B0/P bounds and fac/dc identification
NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt26

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m208 : epeakE 570 208 < (1 + (8 / 3) * (2 / 3) ^ 208) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 570) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 570) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (570 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m208 {s : ℕ} (hs : 570 ≤ s) :
    epeakE s 208 < (1 + (8 / 3) * (2 / 3) ^ 208) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m208

theorem dc_neg_of_ge_m208 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 208)) / 16 + G / (64 * 3 ^ 208))
        + epeakE s 208)
    (hs : 570 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m208

theorem threshold_m209 : epeakE 573 209 < (1 + (8 / 3) * (2 / 3) ^ 209) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 573) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 573) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (573 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m209 {s : ℕ} (hs : 573 ≤ s) :
    epeakE s 209 < (1 + (8 / 3) * (2 / 3) ^ 209) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m209

theorem dc_neg_of_ge_m209 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 209)) / 16 + G / (64 * 3 ^ 209))
        + epeakE s 209)
    (hs : 573 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m209

theorem threshold_m210 : epeakE 576 210 < (1 + (8 / 3) * (2 / 3) ^ 210) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 576) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 576) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (576 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m210 {s : ℕ} (hs : 576 ≤ s) :
    epeakE s 210 < (1 + (8 / 3) * (2 / 3) ^ 210) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m210

theorem dc_neg_of_ge_m210 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 210)) / 16 + G / (64 * 3 ^ 210))
        + epeakE s 210)
    (hs : 576 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m210

theorem threshold_m211 : epeakE 579 211 < (1 + (8 / 3) * (2 / 3) ^ 211) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 579) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 579) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (579 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m211 {s : ℕ} (hs : 579 ≤ s) :
    epeakE s 211 < (1 + (8 / 3) * (2 / 3) ^ 211) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m211

theorem dc_neg_of_ge_m211 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 211)) / 16 + G / (64 * 3 ^ 211))
        + epeakE s 211)
    (hs : 579 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m211

theorem threshold_m212 : epeakE 581 212 < (1 + (8 / 3) * (2 / 3) ^ 212) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 581) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 581) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (581 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m212 {s : ℕ} (hs : 581 ≤ s) :
    epeakE s 212 < (1 + (8 / 3) * (2 / 3) ^ 212) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m212

theorem dc_neg_of_ge_m212 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 212)) / 16 + G / (64 * 3 ^ 212))
        + epeakE s 212)
    (hs : 581 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m212

theorem threshold_m213 : epeakE 584 213 < (1 + (8 / 3) * (2 / 3) ^ 213) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 584) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 584) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (584 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m213 {s : ℕ} (hs : 584 ≤ s) :
    epeakE s 213 < (1 + (8 / 3) * (2 / 3) ^ 213) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m213

theorem dc_neg_of_ge_m213 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 213)) / 16 + G / (64 * 3 ^ 213))
        + epeakE s 213)
    (hs : 584 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m213

theorem threshold_m214 : epeakE 587 214 < (1 + (8 / 3) * (2 / 3) ^ 214) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 587) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 587) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (587 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m214 {s : ℕ} (hs : 587 ≤ s) :
    epeakE s 214 < (1 + (8 / 3) * (2 / 3) ^ 214) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m214

theorem dc_neg_of_ge_m214 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 214)) / 16 + G / (64 * 3 ^ 214))
        + epeakE s 214)
    (hs : 587 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m214

theorem threshold_m215 : epeakE 589 215 < (1 + (8 / 3) * (2 / 3) ^ 215) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 589) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 589) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (589 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m215 {s : ℕ} (hs : 589 ≤ s) :
    epeakE s 215 < (1 + (8 / 3) * (2 / 3) ^ 215) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m215

theorem dc_neg_of_ge_m215 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 215)) / 16 + G / (64 * 3 ^ 215))
        + epeakE s 215)
    (hs : 589 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m215

end CollatzConjecture.EPeakDcThresholdsExt26
