import Collatz.Community.Ledger.EPeakDcThresholdsExt59

/- [lean-e] dc sign thresholds m=480..487 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext59 as specified; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt60

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m480 : epeakE 1307 480 < (1 + (8 / 3) * (2 / 3) ^ 480) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1307) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1307) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1307 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 479) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 480) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 481) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 480) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m480 {s : ℕ} (hs : 1307 ≤ s) :
    epeakE s 480 < (1 + (8 / 3) * (2 / 3) ^ 480) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m480

theorem dc_neg_of_ge_m480 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 480)) / 16 + G / (64 * 3 ^ 480))
        + epeakE s 480)
    (hs : 1307 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m480

theorem threshold_m481 : epeakE 1310 481 < (1 + (8 / 3) * (2 / 3) ^ 481) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1310) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1310) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1310 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 480) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 481) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 482) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 481) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m481 {s : ℕ} (hs : 1310 ≤ s) :
    epeakE s 481 < (1 + (8 / 3) * (2 / 3) ^ 481) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m481

theorem dc_neg_of_ge_m481 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 481)) / 16 + G / (64 * 3 ^ 481))
        + epeakE s 481)
    (hs : 1310 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m481

theorem threshold_m482 : epeakE 1313 482 < (1 + (8 / 3) * (2 / 3) ^ 482) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1313) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1313) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1313 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 481) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 482) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 483) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 482) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m482 {s : ℕ} (hs : 1313 ≤ s) :
    epeakE s 482 < (1 + (8 / 3) * (2 / 3) ^ 482) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m482

theorem dc_neg_of_ge_m482 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 482)) / 16 + G / (64 * 3 ^ 482))
        + epeakE s 482)
    (hs : 1313 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m482

theorem threshold_m483 : epeakE 1316 483 < (1 + (8 / 3) * (2 / 3) ^ 483) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1316) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1316) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1316 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 482) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 483) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 484) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 483) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m483 {s : ℕ} (hs : 1316 ≤ s) :
    epeakE s 483 < (1 + (8 / 3) * (2 / 3) ^ 483) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m483

theorem dc_neg_of_ge_m483 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 483)) / 16 + G / (64 * 3 ^ 483))
        + epeakE s 483)
    (hs : 1316 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m483

theorem threshold_m484 : epeakE 1318 484 < (1 + (8 / 3) * (2 / 3) ^ 484) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1318) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1318) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1318 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 483) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 484) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 485) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 484) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m484 {s : ℕ} (hs : 1318 ≤ s) :
    epeakE s 484 < (1 + (8 / 3) * (2 / 3) ^ 484) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m484

theorem dc_neg_of_ge_m484 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 484)) / 16 + G / (64 * 3 ^ 484))
        + epeakE s 484)
    (hs : 1318 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m484

theorem threshold_m485 : epeakE 1321 485 < (1 + (8 / 3) * (2 / 3) ^ 485) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1321) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1321) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1321 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 484) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 485) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 486) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 485) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m485 {s : ℕ} (hs : 1321 ≤ s) :
    epeakE s 485 < (1 + (8 / 3) * (2 / 3) ^ 485) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m485

theorem dc_neg_of_ge_m485 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 485)) / 16 + G / (64 * 3 ^ 485))
        + epeakE s 485)
    (hs : 1321 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m485

theorem threshold_m486 : epeakE 1324 486 < (1 + (8 / 3) * (2 / 3) ^ 486) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1324) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1324) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1324 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 485) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 486) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 487) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 486) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m486 {s : ℕ} (hs : 1324 ≤ s) :
    epeakE s 486 < (1 + (8 / 3) * (2 / 3) ^ 486) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m486

theorem dc_neg_of_ge_m486 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 486)) / 16 + G / (64 * 3 ^ 486))
        + epeakE s 486)
    (hs : 1324 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m486

theorem threshold_m487 : epeakE 1326 487 < (1 + (8 / 3) * (2 / 3) ^ 487) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1326) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1326) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1326 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 486) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 487) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 488) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 487) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m487 {s : ℕ} (hs : 1326 ≤ s) :
    epeakE s 487 < (1 + (8 / 3) * (2 / 3) ^ 487) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m487

theorem dc_neg_of_ge_m487 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 487)) / 16 + G / (64 * 3 ^ 487))
        + epeakE s 487)
    (hs : 1326 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m487

end CollatzConjecture.EPeakDcThresholdsExt60
