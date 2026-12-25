import Collatz.Community.Ledger.EPeakDcThresholdsExt29

/- [lean-e] dc sign thresholds m=240..247 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt30

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m240 : epeakE 657 240 < (1 + (8 / 3) * (2 / 3) ^ 240) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 657) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 657) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (657 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m240 {s : ℕ} (hs : 657 ≤ s) :
    epeakE s 240 < (1 + (8 / 3) * (2 / 3) ^ 240) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m240

theorem dc_neg_of_ge_m240 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 240)) / 16 + G / (64 * 3 ^ 240))
        + epeakE s 240)
    (hs : 657 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m240

theorem threshold_m241 : epeakE 660 241 < (1 + (8 / 3) * (2 / 3) ^ 241) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 660) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 660) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (660 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m241 {s : ℕ} (hs : 660 ≤ s) :
    epeakE s 241 < (1 + (8 / 3) * (2 / 3) ^ 241) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m241

theorem dc_neg_of_ge_m241 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 241)) / 16 + G / (64 * 3 ^ 241))
        + epeakE s 241)
    (hs : 660 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m241

theorem threshold_m242 : epeakE 663 242 < (1 + (8 / 3) * (2 / 3) ^ 242) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 663) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 663) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (663 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m242 {s : ℕ} (hs : 663 ≤ s) :
    epeakE s 242 < (1 + (8 / 3) * (2 / 3) ^ 242) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m242

theorem dc_neg_of_ge_m242 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 242)) / 16 + G / (64 * 3 ^ 242))
        + epeakE s 242)
    (hs : 663 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m242

theorem threshold_m243 : epeakE 665 243 < (1 + (8 / 3) * (2 / 3) ^ 243) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 665) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 665) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (665 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m243 {s : ℕ} (hs : 665 ≤ s) :
    epeakE s 243 < (1 + (8 / 3) * (2 / 3) ^ 243) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m243

theorem dc_neg_of_ge_m243 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 243)) / 16 + G / (64 * 3 ^ 243))
        + epeakE s 243)
    (hs : 665 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m243

theorem threshold_m244 : epeakE 668 244 < (1 + (8 / 3) * (2 / 3) ^ 244) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 668) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 668) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (668 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m244 {s : ℕ} (hs : 668 ≤ s) :
    epeakE s 244 < (1 + (8 / 3) * (2 / 3) ^ 244) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m244

theorem dc_neg_of_ge_m244 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 244)) / 16 + G / (64 * 3 ^ 244))
        + epeakE s 244)
    (hs : 668 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m244

theorem threshold_m245 : epeakE 671 245 < (1 + (8 / 3) * (2 / 3) ^ 245) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 671) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 671) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (671 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m245 {s : ℕ} (hs : 671 ≤ s) :
    epeakE s 245 < (1 + (8 / 3) * (2 / 3) ^ 245) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m245

theorem dc_neg_of_ge_m245 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 245)) / 16 + G / (64 * 3 ^ 245))
        + epeakE s 245)
    (hs : 671 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m245

theorem threshold_m246 : epeakE 673 246 < (1 + (8 / 3) * (2 / 3) ^ 246) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 673) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 673) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (673 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m246 {s : ℕ} (hs : 673 ≤ s) :
    epeakE s 246 < (1 + (8 / 3) * (2 / 3) ^ 246) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m246

theorem dc_neg_of_ge_m246 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 246)) / 16 + G / (64 * 3 ^ 246))
        + epeakE s 246)
    (hs : 673 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m246

theorem threshold_m247 : epeakE 676 247 < (1 + (8 / 3) * (2 / 3) ^ 247) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 676) = ((108 / 125 : ℝ) ^ 128) ^ 5 * (108 / 125 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 676) = ((2 / 3 : ℝ) ^ 128) ^ 5 * (2 / 3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (676 + 2)) = ((2 : ℝ) ^ 128) ^ 5 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m247 {s : ℕ} (hs : 676 ≤ s) :
    epeakE s 247 < (1 + (8 / 3) * (2 / 3) ^ 247) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m247

theorem dc_neg_of_ge_m247 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 247)) / 16 + G / (64 * 3 ^ 247))
        + epeakE s 247)
    (hs : 676 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m247

end CollatzConjecture.EPeakDcThresholdsExt30
