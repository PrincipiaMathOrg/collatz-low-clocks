import Collatz.Community.Ledger.EPeakDcThresholdsExt20

/- [lean-e] dc sign thresholds m=168..175 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt21

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m168 : epeakE 462 168 < (1 + (8 / 3) * (2 / 3) ^ 168) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 462) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 462) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (462 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m168 {s : ℕ} (hs : 462 ≤ s) :
    epeakE s 168 < (1 + (8 / 3) * (2 / 3) ^ 168) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m168

theorem dc_neg_of_ge_m168 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 168)) / 16 + G / (64 * 3 ^ 168))
        + epeakE s 168)
    (hs : 462 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m168

theorem threshold_m169 : epeakE 465 169 < (1 + (8 / 3) * (2 / 3) ^ 169) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 465) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 465) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (465 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m169 {s : ℕ} (hs : 465 ≤ s) :
    epeakE s 169 < (1 + (8 / 3) * (2 / 3) ^ 169) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m169

theorem dc_neg_of_ge_m169 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 169)) / 16 + G / (64 * 3 ^ 169))
        + epeakE s 169)
    (hs : 465 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m169

theorem threshold_m170 : epeakE 468 170 < (1 + (8 / 3) * (2 / 3) ^ 170) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 468) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 468) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (468 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m170 {s : ℕ} (hs : 468 ≤ s) :
    epeakE s 170 < (1 + (8 / 3) * (2 / 3) ^ 170) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m170

theorem dc_neg_of_ge_m170 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 170)) / 16 + G / (64 * 3 ^ 170))
        + epeakE s 170)
    (hs : 468 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m170

theorem threshold_m171 : epeakE 470 171 < (1 + (8 / 3) * (2 / 3) ^ 171) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 470) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 470) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (470 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m171 {s : ℕ} (hs : 470 ≤ s) :
    epeakE s 171 < (1 + (8 / 3) * (2 / 3) ^ 171) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m171

theorem dc_neg_of_ge_m171 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 171)) / 16 + G / (64 * 3 ^ 171))
        + epeakE s 171)
    (hs : 470 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m171

theorem threshold_m172 : epeakE 473 172 < (1 + (8 / 3) * (2 / 3) ^ 172) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 473) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 473) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (473 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m172 {s : ℕ} (hs : 473 ≤ s) :
    epeakE s 172 < (1 + (8 / 3) * (2 / 3) ^ 172) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m172

theorem dc_neg_of_ge_m172 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 172)) / 16 + G / (64 * 3 ^ 172))
        + epeakE s 172)
    (hs : 473 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m172

theorem threshold_m173 : epeakE 476 173 < (1 + (8 / 3) * (2 / 3) ^ 173) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 476) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 476) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (476 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m173 {s : ℕ} (hs : 476 ≤ s) :
    epeakE s 173 < (1 + (8 / 3) * (2 / 3) ^ 173) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m173

theorem dc_neg_of_ge_m173 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 173)) / 16 + G / (64 * 3 ^ 173))
        + epeakE s 173)
    (hs : 476 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m173

theorem threshold_m174 : epeakE 478 174 < (1 + (8 / 3) * (2 / 3) ^ 174) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 478) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 478) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (478 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m174 {s : ℕ} (hs : 478 ≤ s) :
    epeakE s 174 < (1 + (8 / 3) * (2 / 3) ^ 174) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m174

theorem dc_neg_of_ge_m174 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 174)) / 16 + G / (64 * 3 ^ 174))
        + epeakE s 174)
    (hs : 478 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m174

theorem threshold_m175 : epeakE 481 175 < (1 + (8 / 3) * (2 / 3) ^ 175) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 481) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 481) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (481 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m175 {s : ℕ} (hs : 481 ≤ s) :
    epeakE s 175 < (1 + (8 / 3) * (2 / 3) ^ 175) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m175

theorem dc_neg_of_ge_m175 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 175)) / 16 + G / (64 * 3 ^ 175))
        + epeakE s 175)
    (hs : 481 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m175

end CollatzConjecture.EPeakDcThresholdsExt21
