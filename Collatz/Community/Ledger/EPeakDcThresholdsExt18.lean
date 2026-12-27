import Collatz.Community.Ledger.EPeakDcThresholdsExt17

/- [lean-e] dc sign thresholds m=144..151 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt18

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m144 : epeakE 397 144 < (1 + (8 / 3) * (2 / 3) ^ 144) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 397) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 141 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 397) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 141 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (397 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 141 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m144 {s : ℕ} (hs : 397 ≤ s) :
    epeakE s 144 < (1 + (8 / 3) * (2 / 3) ^ 144) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m144

theorem dc_neg_of_ge_m144 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 144)) / 16 + G / (64 * 3 ^ 144))
        + epeakE s 144)
    (hs : 397 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m144

theorem threshold_m145 : epeakE 400 145 < (1 + (8 / 3) * (2 / 3) ^ 145) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 400) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 144 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 400) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 144 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (400 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 144 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m145 {s : ℕ} (hs : 400 ≤ s) :
    epeakE s 145 < (1 + (8 / 3) * (2 / 3) ^ 145) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m145

theorem dc_neg_of_ge_m145 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 145)) / 16 + G / (64 * 3 ^ 145))
        + epeakE s 145)
    (hs : 400 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m145

theorem threshold_m146 : epeakE 402 146 < (1 + (8 / 3) * (2 / 3) ^ 146) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 402) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 146 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 402) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 146 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (402 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 146 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m146 {s : ℕ} (hs : 402 ≤ s) :
    epeakE s 146 < (1 + (8 / 3) * (2 / 3) ^ 146) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m146

theorem dc_neg_of_ge_m146 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 146)) / 16 + G / (64 * 3 ^ 146))
        + epeakE s 146)
    (hs : 402 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m146

theorem threshold_m147 : epeakE 405 147 < (1 + (8 / 3) * (2 / 3) ^ 147) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 405) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 149 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 405) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 149 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (405 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 149 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m147 {s : ℕ} (hs : 405 ≤ s) :
    epeakE s 147 < (1 + (8 / 3) * (2 / 3) ^ 147) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m147

theorem dc_neg_of_ge_m147 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 147)) / 16 + G / (64 * 3 ^ 147))
        + epeakE s 147)
    (hs : 405 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m147

theorem threshold_m148 : epeakE 408 148 < (1 + (8 / 3) * (2 / 3) ^ 148) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 408) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 152 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 408) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 152 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (408 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 152 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m148 {s : ℕ} (hs : 408 ≤ s) :
    epeakE s 148 < (1 + (8 / 3) * (2 / 3) ^ 148) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m148

theorem dc_neg_of_ge_m148 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 148)) / 16 + G / (64 * 3 ^ 148))
        + epeakE s 148)
    (hs : 408 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m148

theorem threshold_m149 : epeakE 411 149 < (1 + (8 / 3) * (2 / 3) ^ 149) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 411) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 155 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 411) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 155 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (411 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 155 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m149 {s : ℕ} (hs : 411 ≤ s) :
    epeakE s 149 < (1 + (8 / 3) * (2 / 3) ^ 149) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m149

theorem dc_neg_of_ge_m149 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 149)) / 16 + G / (64 * 3 ^ 149))
        + epeakE s 149)
    (hs : 411 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m149

theorem threshold_m150 : epeakE 413 150 < (1 + (8 / 3) * (2 / 3) ^ 150) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 413) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 157 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 413) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 157 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (413 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 157 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m150 {s : ℕ} (hs : 413 ≤ s) :
    epeakE s 150 < (1 + (8 / 3) * (2 / 3) ^ 150) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m150

theorem dc_neg_of_ge_m150 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 150)) / 16 + G / (64 * 3 ^ 150))
        + epeakE s 150)
    (hs : 413 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m150

theorem threshold_m151 : epeakE 416 151 < (1 + (8 / 3) * (2 / 3) ^ 151) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 416) = ((108 / 125 : ℝ) ^ 128) ^ 2 * (108 / 125 : ℝ) ^ 160 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 416) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 160 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (416 + 2)) = ((2 : ℝ) ^ 129) ^ 2 * (2 : ℝ) ^ 160 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m151 {s : ℕ} (hs : 416 ≤ s) :
    epeakE s 151 < (1 + (8 / 3) * (2 / 3) ^ 151) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m151

theorem dc_neg_of_ge_m151 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 151)) / 16 + G / (64 * 3 ^ 151))
        + epeakE s 151)
    (hs : 416 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m151

end CollatzConjecture.EPeakDcThresholdsExt18
