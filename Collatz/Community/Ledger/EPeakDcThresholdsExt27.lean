import Collatz.Community.Ledger.EPeakDcThresholdsExt26

/- [lean-e] dc sign thresholds m=216..223 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt27

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m216 : epeakE 592 216 < (1 + (8 / 3) * (2 / 3) ^ 216) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 592) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 592) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (592 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m216 {s : ℕ} (hs : 592 ≤ s) :
    epeakE s 216 < (1 + (8 / 3) * (2 / 3) ^ 216) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m216

theorem dc_neg_of_ge_m216 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 216)) / 16 + G / (64 * 3 ^ 216))
        + epeakE s 216)
    (hs : 592 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m216

theorem threshold_m217 : epeakE 595 217 < (1 + (8 / 3) * (2 / 3) ^ 217) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 595) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 595) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (595 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m217 {s : ℕ} (hs : 595 ≤ s) :
    epeakE s 217 < (1 + (8 / 3) * (2 / 3) ^ 217) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m217

theorem dc_neg_of_ge_m217 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 217)) / 16 + G / (64 * 3 ^ 217))
        + epeakE s 217)
    (hs : 595 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m217

theorem threshold_m218 : epeakE 598 218 < (1 + (8 / 3) * (2 / 3) ^ 218) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 598) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 598) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (598 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m218 {s : ℕ} (hs : 598 ≤ s) :
    epeakE s 218 < (1 + (8 / 3) * (2 / 3) ^ 218) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m218

theorem dc_neg_of_ge_m218 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 218)) / 16 + G / (64 * 3 ^ 218))
        + epeakE s 218)
    (hs : 598 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m218

theorem threshold_m219 : epeakE 600 219 < (1 + (8 / 3) * (2 / 3) ^ 219) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 600) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 600) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (600 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m219 {s : ℕ} (hs : 600 ≤ s) :
    epeakE s 219 < (1 + (8 / 3) * (2 / 3) ^ 219) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m219

theorem dc_neg_of_ge_m219 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 219)) / 16 + G / (64 * 3 ^ 219))
        + epeakE s 219)
    (hs : 600 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m219

theorem threshold_m220 : epeakE 603 220 < (1 + (8 / 3) * (2 / 3) ^ 220) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 603) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 603) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (603 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m220 {s : ℕ} (hs : 603 ≤ s) :
    epeakE s 220 < (1 + (8 / 3) * (2 / 3) ^ 220) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m220

theorem dc_neg_of_ge_m220 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 220)) / 16 + G / (64 * 3 ^ 220))
        + epeakE s 220)
    (hs : 603 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m220

theorem threshold_m221 : epeakE 606 221 < (1 + (8 / 3) * (2 / 3) ^ 221) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 606) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 606) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (606 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m221 {s : ℕ} (hs : 606 ≤ s) :
    epeakE s 221 < (1 + (8 / 3) * (2 / 3) ^ 221) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m221

theorem dc_neg_of_ge_m221 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 221)) / 16 + G / (64 * 3 ^ 221))
        + epeakE s 221)
    (hs : 606 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m221

theorem threshold_m222 : epeakE 608 222 < (1 + (8 / 3) * (2 / 3) ^ 222) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 608) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 608) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (608 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m222 {s : ℕ} (hs : 608 ≤ s) :
    epeakE s 222 < (1 + (8 / 3) * (2 / 3) ^ 222) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m222

theorem dc_neg_of_ge_m222 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 222)) / 16 + G / (64 * 3 ^ 222))
        + epeakE s 222)
    (hs : 608 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m222

theorem threshold_m223 : epeakE 611 223 < (1 + (8 / 3) * (2 / 3) ^ 223) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 611) = ((108 / 125 : ℝ) ^ 128) ^ 4 * (108 / 125 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 611) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (611 + 2)) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m223 {s : ℕ} (hs : 611 ≤ s) :
    epeakE s 223 < (1 + (8 / 3) * (2 / 3) ^ 223) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m223

theorem dc_neg_of_ge_m223 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 223)) / 16 + G / (64 * 3 ^ 223))
        + epeakE s 223)
    (hs : 611 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m223

end CollatzConjecture.EPeakDcThresholdsExt27
