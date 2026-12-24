import Collatz.Community.Ledger.EPeakDcThresholdsExt41

/- [lean-e] dc sign thresholds m=336..343 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext41; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt42

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m336 : epeakE 917 336 < (1 + (8 / 3) * (2 / 3) ^ 336) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 917) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 917) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (917 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 335) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 336) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 337) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 336) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m336 {s : ℕ} (hs : 917 ≤ s) :
    epeakE s 336 < (1 + (8 / 3) * (2 / 3) ^ 336) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m336

theorem dc_neg_of_ge_m336 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 336)) / 16 + G / (64 * 3 ^ 336))
        + epeakE s 336)
    (hs : 917 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m336

theorem threshold_m337 : epeakE 920 337 < (1 + (8 / 3) * (2 / 3) ^ 337) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 920) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 920) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (920 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 336) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 337) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 338) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 337) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m337 {s : ℕ} (hs : 920 ≤ s) :
    epeakE s 337 < (1 + (8 / 3) * (2 / 3) ^ 337) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m337

theorem dc_neg_of_ge_m337 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 337)) / 16 + G / (64 * 3 ^ 337))
        + epeakE s 337)
    (hs : 920 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m337

theorem threshold_m338 : epeakE 923 338 < (1 + (8 / 3) * (2 / 3) ^ 338) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 923) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 923) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (923 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 337) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 338) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 339) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 338) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m338 {s : ℕ} (hs : 923 ≤ s) :
    epeakE s 338 < (1 + (8 / 3) * (2 / 3) ^ 338) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m338

theorem dc_neg_of_ge_m338 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 338)) / 16 + G / (64 * 3 ^ 338))
        + epeakE s 338)
    (hs : 923 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m338

theorem threshold_m339 : epeakE 925 339 < (1 + (8 / 3) * (2 / 3) ^ 339) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 925) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 925) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (925 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 338) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 339) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 340) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 339) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m339 {s : ℕ} (hs : 925 ≤ s) :
    epeakE s 339 < (1 + (8 / 3) * (2 / 3) ^ 339) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m339

theorem dc_neg_of_ge_m339 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 339)) / 16 + G / (64 * 3 ^ 339))
        + epeakE s 339)
    (hs : 925 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m339

theorem threshold_m340 : epeakE 928 340 < (1 + (8 / 3) * (2 / 3) ^ 340) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 928) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 928) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (928 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 339) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 340) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 341) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 340) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m340 {s : ℕ} (hs : 928 ≤ s) :
    epeakE s 340 < (1 + (8 / 3) * (2 / 3) ^ 340) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m340

theorem dc_neg_of_ge_m340 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 340)) / 16 + G / (64 * 3 ^ 340))
        + epeakE s 340)
    (hs : 928 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m340

theorem threshold_m341 : epeakE 931 341 < (1 + (8 / 3) * (2 / 3) ^ 341) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 931) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 931) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (931 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 340) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 341) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 342) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 341) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m341 {s : ℕ} (hs : 931 ≤ s) :
    epeakE s 341 < (1 + (8 / 3) * (2 / 3) ^ 341) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m341

theorem dc_neg_of_ge_m341 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 341)) / 16 + G / (64 * 3 ^ 341))
        + epeakE s 341)
    (hs : 931 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m341

theorem threshold_m342 : epeakE 934 342 < (1 + (8 / 3) * (2 / 3) ^ 342) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 934) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 934) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (934 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 341) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 342) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 343) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 342) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m342 {s : ℕ} (hs : 934 ≤ s) :
    epeakE s 342 < (1 + (8 / 3) * (2 / 3) ^ 342) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m342

theorem dc_neg_of_ge_m342 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 342)) / 16 + G / (64 * 3 ^ 342))
        + epeakE s 342)
    (hs : 934 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m342

theorem threshold_m343 : epeakE 936 343 < (1 + (8 / 3) * (2 / 3) ^ 343) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 936) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 936) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (936 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 342) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 343) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 344) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 343) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m343 {s : ℕ} (hs : 936 ≤ s) :
    epeakE s 343 < (1 + (8 / 3) * (2 / 3) ^ 343) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m343

theorem dc_neg_of_ge_m343 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 343)) / 16 + G / (64 * 3 ^ 343))
        + epeakE s 343)
    (hs : 936 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m343

end CollatzConjecture.EPeakDcThresholdsExt42
