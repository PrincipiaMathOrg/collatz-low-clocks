import Collatz.Community.Ledger.EPeakDcThresholdsExt18

/- [lean-e] dc sign thresholds m=160..167 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt20

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m160 : epeakE 440 160 < (1 + (8 / 3) * (2 / 3) ^ 160) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 440) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 440) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (440 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m160 {s : ℕ} (hs : 440 ≤ s) :
    epeakE s 160 < (1 + (8 / 3) * (2 / 3) ^ 160) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m160

theorem dc_neg_of_ge_m160 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 160)) / 16 + G / (64 * 3 ^ 160))
        + epeakE s 160)
    (hs : 440 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m160

theorem threshold_m161 : epeakE 443 161 < (1 + (8 / 3) * (2 / 3) ^ 161) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 443) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 443) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (443 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m161 {s : ℕ} (hs : 443 ≤ s) :
    epeakE s 161 < (1 + (8 / 3) * (2 / 3) ^ 161) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m161

theorem dc_neg_of_ge_m161 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 161)) / 16 + G / (64 * 3 ^ 161))
        + epeakE s 161)
    (hs : 443 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m161

theorem threshold_m162 : epeakE 446 162 < (1 + (8 / 3) * (2 / 3) ^ 162) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 446) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 446) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (446 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m162 {s : ℕ} (hs : 446 ≤ s) :
    epeakE s 162 < (1 + (8 / 3) * (2 / 3) ^ 162) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m162

theorem dc_neg_of_ge_m162 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 162)) / 16 + G / (64 * 3 ^ 162))
        + epeakE s 162)
    (hs : 446 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m162

theorem threshold_m163 : epeakE 449 163 < (1 + (8 / 3) * (2 / 3) ^ 163) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 449) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 449) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (449 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m163 {s : ℕ} (hs : 449 ≤ s) :
    epeakE s 163 < (1 + (8 / 3) * (2 / 3) ^ 163) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m163

theorem dc_neg_of_ge_m163 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 163)) / 16 + G / (64 * 3 ^ 163))
        + epeakE s 163)
    (hs : 449 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m163

theorem threshold_m164 : epeakE 451 164 < (1 + (8 / 3) * (2 / 3) ^ 164) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 451) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 451) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (451 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m164 {s : ℕ} (hs : 451 ≤ s) :
    epeakE s 164 < (1 + (8 / 3) * (2 / 3) ^ 164) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m164

theorem dc_neg_of_ge_m164 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 164)) / 16 + G / (64 * 3 ^ 164))
        + epeakE s 164)
    (hs : 451 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m164

theorem threshold_m165 : epeakE 454 165 < (1 + (8 / 3) * (2 / 3) ^ 165) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 454) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 454) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (454 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m165 {s : ℕ} (hs : 454 ≤ s) :
    epeakE s 165 < (1 + (8 / 3) * (2 / 3) ^ 165) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m165

theorem dc_neg_of_ge_m165 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 165)) / 16 + G / (64 * 3 ^ 165))
        + epeakE s 165)
    (hs : 454 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m165

theorem threshold_m166 : epeakE 457 166 < (1 + (8 / 3) * (2 / 3) ^ 166) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 457) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 457) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (457 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m166 {s : ℕ} (hs : 457 ≤ s) :
    epeakE s 166 < (1 + (8 / 3) * (2 / 3) ^ 166) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m166

theorem dc_neg_of_ge_m166 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 166)) / 16 + G / (64 * 3 ^ 166))
        + epeakE s 166)
    (hs : 457 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m166

theorem threshold_m167 : epeakE 459 167 < (1 + (8 / 3) * (2 / 3) ^ 167) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 459) = ((108 / 125 : ℝ) ^ 128) ^ 3 * (108 / 125 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 459) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (459 + 2)) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m167 {s : ℕ} (hs : 459 ≤ s) :
    epeakE s 167 < (1 + (8 / 3) * (2 / 3) ^ 167) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m167

theorem dc_neg_of_ge_m167 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 167)) / 16 + G / (64 * 3 ^ 167))
        + epeakE s 167)
    (hs : 459 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m167

end CollatzConjecture.EPeakDcThresholdsExt20
