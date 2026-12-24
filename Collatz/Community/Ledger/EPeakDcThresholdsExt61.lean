import Collatz.Community.Ledger.EPeakDcThresholdsExt60

/- [lean-e] dc sign thresholds m=488..495 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext60 as specified; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt61

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m488 : epeakE 1329 488 < (1 + (8 / 3) * (2 / 3) ^ 488) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1329) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1329) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1329 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 487) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 488) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 489) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 488) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m488 {s : ℕ} (hs : 1329 ≤ s) :
    epeakE s 488 < (1 + (8 / 3) * (2 / 3) ^ 488) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m488

theorem dc_neg_of_ge_m488 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 488)) / 16 + G / (64 * 3 ^ 488))
        + epeakE s 488)
    (hs : 1329 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m488

theorem threshold_m489 : epeakE 1332 489 < (1 + (8 / 3) * (2 / 3) ^ 489) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1332) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1332) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1332 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 488) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 489) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 490) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 489) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m489 {s : ℕ} (hs : 1332 ≤ s) :
    epeakE s 489 < (1 + (8 / 3) * (2 / 3) ^ 489) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m489

theorem dc_neg_of_ge_m489 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 489)) / 16 + G / (64 * 3 ^ 489))
        + epeakE s 489)
    (hs : 1332 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m489

theorem threshold_m490 : epeakE 1335 490 < (1 + (8 / 3) * (2 / 3) ^ 490) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1335) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1335) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1335 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 489) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 490) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 491) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 490) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m490 {s : ℕ} (hs : 1335 ≤ s) :
    epeakE s 490 < (1 + (8 / 3) * (2 / 3) ^ 490) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m490

theorem dc_neg_of_ge_m490 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 490)) / 16 + G / (64 * 3 ^ 490))
        + epeakE s 490)
    (hs : 1335 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m490

theorem threshold_m491 : epeakE 1337 491 < (1 + (8 / 3) * (2 / 3) ^ 491) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1337) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1337) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1337 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 59 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 490) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 491) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 492) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 491) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m491 {s : ℕ} (hs : 1337 ≤ s) :
    epeakE s 491 < (1 + (8 / 3) * (2 / 3) ^ 491) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m491

theorem dc_neg_of_ge_m491 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 491)) / 16 + G / (64 * 3 ^ 491))
        + epeakE s 491)
    (hs : 1337 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m491

theorem threshold_m492 : epeakE 1340 492 < (1 + (8 / 3) * (2 / 3) ^ 492) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1340) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1340) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1340 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 62 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 491) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 492) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 493) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 492) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m492 {s : ℕ} (hs : 1340 ≤ s) :
    epeakE s 492 < (1 + (8 / 3) * (2 / 3) ^ 492) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m492

theorem dc_neg_of_ge_m492 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 492)) / 16 + G / (64 * 3 ^ 492))
        + epeakE s 492)
    (hs : 1340 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m492

theorem threshold_m493 : epeakE 1343 493 < (1 + (8 / 3) * (2 / 3) ^ 493) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1343) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1343) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1343 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 492) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 493) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 494) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 493) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m493 {s : ℕ} (hs : 1343 ≤ s) :
    epeakE s 493 < (1 + (8 / 3) * (2 / 3) ^ 493) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m493

theorem dc_neg_of_ge_m493 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 493)) / 16 + G / (64 * 3 ^ 493))
        + epeakE s 493)
    (hs : 1343 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m493

theorem threshold_m494 : epeakE 1345 494 < (1 + (8 / 3) * (2 / 3) ^ 494) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1345) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1345) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1345 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 493) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 494) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 495) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 494) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m494 {s : ℕ} (hs : 1345 ≤ s) :
    epeakE s 494 < (1 + (8 / 3) * (2 / 3) ^ 494) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m494

theorem dc_neg_of_ge_m494 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 494)) / 16 + G / (64 * 3 ^ 494))
        + epeakE s 494)
    (hs : 1345 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m494

theorem threshold_m495 : epeakE 1348 495 < (1 + (8 / 3) * (2 / 3) ^ 495) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1348) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1348) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1348 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 70 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 494) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 495) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 496) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 495) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m495 {s : ℕ} (hs : 1348 ≤ s) :
    epeakE s 495 < (1 + (8 / 3) * (2 / 3) ^ 495) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m495

theorem dc_neg_of_ge_m495 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 495)) / 16 + G / (64 * 3 ^ 495))
        + epeakE s 495)
    (hs : 1348 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m495

end CollatzConjecture.EPeakDcThresholdsExt61
