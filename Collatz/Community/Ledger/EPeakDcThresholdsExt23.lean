import Collatz.Community.Ledger.EPeakDcThresholdsExt22

/- [lean-e] dc sign thresholds m=184..191 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt23

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m184 : epeakE 505 184 < (1 + (8 / 3) * (2 / 3) ^ 184) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 505) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 505) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (505 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m184 {s : ℕ} (hs : 505 ≤ s) :
    epeakE s 184 < (1 + (8 / 3) * (2 / 3) ^ 184) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m184

theorem dc_neg_of_ge_m184 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 184)) / 16 + G / (64 * 3 ^ 184))
        + epeakE s 184)
    (hs : 505 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m184

theorem threshold_m185 : epeakE 508 185 < (1 + (8 / 3) * (2 / 3) ^ 185) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 508) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 508) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (508 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m185 {s : ℕ} (hs : 508 ≤ s) :
    epeakE s 185 < (1 + (8 / 3) * (2 / 3) ^ 185) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m185

theorem dc_neg_of_ge_m185 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 185)) / 16 + G / (64 * 3 ^ 185))
        + epeakE s 185)
    (hs : 508 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m185

theorem threshold_m186 : epeakE 511 186 < (1 + (8 / 3) * (2 / 3) ^ 186) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 511) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 511) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (511 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 129 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m186 {s : ℕ} (hs : 511 ≤ s) :
    epeakE s 186 < (1 + (8 / 3) * (2 / 3) ^ 186) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m186

theorem dc_neg_of_ge_m186 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 186)) / 16 + G / (64 * 3 ^ 186))
        + epeakE s 186)
    (hs : 511 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m186

theorem threshold_m187 : epeakE 514 187 < (1 + (8 / 3) * (2 / 3) ^ 187) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 514) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 130 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 514) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 130 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (514 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 132 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m187 {s : ℕ} (hs : 514 ≤ s) :
    epeakE s 187 < (1 + (8 / 3) * (2 / 3) ^ 187) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m187

theorem dc_neg_of_ge_m187 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 187)) / 16 + G / (64 * 3 ^ 187))
        + epeakE s 187)
    (hs : 514 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m187

theorem threshold_m188 : epeakE 516 188 < (1 + (8 / 3) * (2 / 3) ^ 188) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 516) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 132 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 516) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 132 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (516 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 134 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m188 {s : ℕ} (hs : 516 ≤ s) :
    epeakE s 188 < (1 + (8 / 3) * (2 / 3) ^ 188) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m188

theorem dc_neg_of_ge_m188 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 188)) / 16 + G / (64 * 3 ^ 188))
        + epeakE s 188)
    (hs : 516 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m188

theorem threshold_m189 : epeakE 519 189 < (1 + (8 / 3) * (2 / 3) ^ 189) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 519) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 135 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 519) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 135 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (519 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 137 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m189 {s : ℕ} (hs : 519 ≤ s) :
    epeakE s 189 < (1 + (8 / 3) * (2 / 3) ^ 189) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m189

theorem dc_neg_of_ge_m189 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 189)) / 16 + G / (64 * 3 ^ 189))
        + epeakE s 189)
    (hs : 519 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m189

theorem threshold_m190 : epeakE 522 190 < (1 + (8 / 3) * (2 / 3) ^ 190) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 522) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 138 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 522) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 138 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (522 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 140 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m190 {s : ℕ} (hs : 522 ≤ s) :
    epeakE s 190 < (1 + (8 / 3) * (2 / 3) ^ 190) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m190

theorem dc_neg_of_ge_m190 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 190)) / 16 + G / (64 * 3 ^ 190))
        + epeakE s 190)
    (hs : 522 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m190

theorem threshold_m191 : epeakE 524 191 < (1 + (8 / 3) * (2 / 3) ^ 191) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 524) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 140 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 524) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 140 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (524 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 142 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m191 {s : ℕ} (hs : 524 ≤ s) :
    epeakE s 191 < (1 + (8 / 3) * (2 / 3) ^ 191) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m191

theorem dc_neg_of_ge_m191 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 191)) / 16 + G / (64 * 3 ^ 191))
        + epeakE s 191)
    (hs : 524 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m191

end CollatzConjecture.EPeakDcThresholdsExt23
