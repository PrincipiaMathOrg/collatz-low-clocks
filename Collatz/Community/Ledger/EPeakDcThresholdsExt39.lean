import Collatz.Community.Ledger.EPeakDcThresholdsExt38

/- [lean-e] dc sign thresholds m=312..319 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext38; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt39

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m312 : epeakE 852 312 < (1 + (8 / 3) * (2 / 3) ^ 312) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 852) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 852) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (852 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 311) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 312) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 313) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 312) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m312 {s : ℕ} (hs : 852 ≤ s) :
    epeakE s 312 < (1 + (8 / 3) * (2 / 3) ^ 312) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m312

theorem dc_neg_of_ge_m312 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 312)) / 16 + G / (64 * 3 ^ 312))
        + epeakE s 312)
    (hs : 852 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m312

theorem threshold_m313 : epeakE 855 313 < (1 + (8 / 3) * (2 / 3) ^ 313) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 855) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 855) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (855 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 312) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 313) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 314) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 313) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m313 {s : ℕ} (hs : 855 ≤ s) :
    epeakE s 313 < (1 + (8 / 3) * (2 / 3) ^ 313) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m313

theorem dc_neg_of_ge_m313 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 313)) / 16 + G / (64 * 3 ^ 313))
        + epeakE s 313)
    (hs : 855 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m313

theorem threshold_m314 : epeakE 858 314 < (1 + (8 / 3) * (2 / 3) ^ 314) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 858) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 858) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (858 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 313) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 314) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 315) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 314) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m314 {s : ℕ} (hs : 858 ≤ s) :
    epeakE s 314 < (1 + (8 / 3) * (2 / 3) ^ 314) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m314

theorem dc_neg_of_ge_m314 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 314)) / 16 + G / (64 * 3 ^ 314))
        + epeakE s 314)
    (hs : 858 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m314

theorem threshold_m315 : epeakE 860 315 < (1 + (8 / 3) * (2 / 3) ^ 315) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 860) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 860) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (860 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 314) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 315) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 316) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 315) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m315 {s : ℕ} (hs : 860 ≤ s) :
    epeakE s 315 < (1 + (8 / 3) * (2 / 3) ^ 315) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m315

theorem dc_neg_of_ge_m315 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 315)) / 16 + G / (64 * 3 ^ 315))
        + epeakE s 315)
    (hs : 860 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m315

theorem threshold_m316 : epeakE 863 316 < (1 + (8 / 3) * (2 / 3) ^ 316) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 863) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 863) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (863 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 315) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 316) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 317) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 316) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m316 {s : ℕ} (hs : 863 ≤ s) :
    epeakE s 316 < (1 + (8 / 3) * (2 / 3) ^ 316) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m316

theorem dc_neg_of_ge_m316 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 316)) / 16 + G / (64 * 3 ^ 316))
        + epeakE s 316)
    (hs : 863 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m316

theorem threshold_m317 : epeakE 866 317 < (1 + (8 / 3) * (2 / 3) ^ 317) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 866) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 866) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (866 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 316) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 317) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 318) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 317) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m317 {s : ℕ} (hs : 866 ≤ s) :
    epeakE s 317 < (1 + (8 / 3) * (2 / 3) ^ 317) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m317

theorem dc_neg_of_ge_m317 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 317)) / 16 + G / (64 * 3 ^ 317))
        + epeakE s 317)
    (hs : 866 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m317

theorem threshold_m318 : epeakE 869 318 < (1 + (8 / 3) * (2 / 3) ^ 318) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 869) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 869) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (869 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 317) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 318) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 319) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 318) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m318 {s : ℕ} (hs : 869 ≤ s) :
    epeakE s 318 < (1 + (8 / 3) * (2 / 3) ^ 318) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m318

theorem dc_neg_of_ge_m318 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 318)) / 16 + G / (64 * 3 ^ 318))
        + epeakE s 318)
    (hs : 869 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m318

theorem threshold_m319 : epeakE 871 319 < (1 + (8 / 3) * (2 / 3) ^ 319) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 871) = ((108 / 125 : ℝ) ^ 128) ^ 6 * (108 / 125 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 871) = ((2 / 3 : ℝ) ^ 128) ^ 6 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (871 + 2)) = ((2 : ℝ) ^ 128) ^ 6 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 318) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 319) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 320) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 319) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m319 {s : ℕ} (hs : 871 ≤ s) :
    epeakE s 319 < (1 + (8 / 3) * (2 / 3) ^ 319) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m319

theorem dc_neg_of_ge_m319 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 319)) / 16 + G / (64 * 3 ^ 319))
        + epeakE s 319)
    (hs : 871 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m319

end CollatzConjecture.EPeakDcThresholdsExt39
