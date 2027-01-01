import Collatz.Community.Ledger.EPeakDcThresholdsExt27

/- [lean-e] dc sign thresholds m=224..231 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt28

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m224 : epeakE 614 224 < (1 + (8 / 3) * (2 / 3) ^ 224) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 614) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 614) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (614 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m224 {s : ℕ} (hs : 614 ≤ s) :
    epeakE s 224 < (1 + (8 / 3) * (2 / 3) ^ 224) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m224

theorem dc_neg_of_ge_m224 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 224)) / 16 + G / (64 * 3 ^ 224))
        + epeakE s 224)
    (hs : 614 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m224

theorem threshold_m225 : epeakE 617 225 < (1 + (8 / 3) * (2 / 3) ^ 225) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 617) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 617) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (617 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m225 {s : ℕ} (hs : 617 ≤ s) :
    epeakE s 225 < (1 + (8 / 3) * (2 / 3) ^ 225) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m225

theorem dc_neg_of_ge_m225 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 225)) / 16 + G / (64 * 3 ^ 225))
        + epeakE s 225)
    (hs : 617 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m225

theorem threshold_m226 : epeakE 619 226 < (1 + (8 / 3) * (2 / 3) ^ 226) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 619) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 619) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (619 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m226 {s : ℕ} (hs : 619 ≤ s) :
    epeakE s 226 < (1 + (8 / 3) * (2 / 3) ^ 226) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m226

theorem dc_neg_of_ge_m226 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 226)) / 16 + G / (64 * 3 ^ 226))
        + epeakE s 226)
    (hs : 619 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m226

theorem threshold_m227 : epeakE 622 227 < (1 + (8 / 3) * (2 / 3) ^ 227) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 622) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 622) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (622 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m227 {s : ℕ} (hs : 622 ≤ s) :
    epeakE s 227 < (1 + (8 / 3) * (2 / 3) ^ 227) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m227

theorem dc_neg_of_ge_m227 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 227)) / 16 + G / (64 * 3 ^ 227))
        + epeakE s 227)
    (hs : 622 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m227

theorem threshold_m228 : epeakE 625 228 < (1 + (8 / 3) * (2 / 3) ^ 228) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 625) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 625) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (625 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m228 {s : ℕ} (hs : 625 ≤ s) :
    epeakE s 228 < (1 + (8 / 3) * (2 / 3) ^ 228) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m228

theorem dc_neg_of_ge_m228 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 228)) / 16 + G / (64 * 3 ^ 228))
        + epeakE s 228)
    (hs : 625 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m228

theorem threshold_m229 : epeakE 627 229 < (1 + (8 / 3) * (2 / 3) ^ 229) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 627) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 627) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (627 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m229 {s : ℕ} (hs : 627 ≤ s) :
    epeakE s 229 < (1 + (8 / 3) * (2 / 3) ^ 229) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m229

theorem dc_neg_of_ge_m229 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 229)) / 16 + G / (64 * 3 ^ 229))
        + epeakE s 229)
    (hs : 627 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m229

theorem threshold_m230 : epeakE 630 230 < (1 + (8 / 3) * (2 / 3) ^ 230) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 630) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 630) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (630 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m230 {s : ℕ} (hs : 630 ≤ s) :
    epeakE s 230 < (1 + (8 / 3) * (2 / 3) ^ 230) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m230

theorem dc_neg_of_ge_m230 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 230)) / 16 + G / (64 * 3 ^ 230))
        + epeakE s 230)
    (hs : 630 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m230

theorem threshold_m231 : epeakE 633 231 < (1 + (8 / 3) * (2 / 3) ^ 231) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 633) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 633) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (633 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m231 {s : ℕ} (hs : 633 ≤ s) :
    epeakE s 231 < (1 + (8 / 3) * (2 / 3) ^ 231) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m231

theorem dc_neg_of_ge_m231 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 231)) / 16 + G / (64 * 3 ^ 231))
        + epeakE s 231)
    (hs : 633 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m231

end CollatzConjecture.EPeakDcThresholdsExt28
