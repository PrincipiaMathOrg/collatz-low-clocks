import Collatz.Community.Ledger.EPeakDcThresholdsExt62

/- [lean-e] dc sign thresholds m=512..519 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Ext63 held by bradley unlanded, so imports landed Ext62 instead (precedent; statements unchanged); proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt64

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m512 : epeakE 1394 512 < (1 + (8 / 3) * (2 / 3) ^ 512) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1394) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1394) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1394 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 511) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 512) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 513) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 512) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m512 {s : ℕ} (hs : 1394 ≤ s) :
    epeakE s 512 < (1 + (8 / 3) * (2 / 3) ^ 512) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m512

theorem dc_neg_of_ge_m512 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 512)) / 16 + G / (64 * 3 ^ 512))
        + epeakE s 512)
    (hs : 1394 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m512

theorem threshold_m513 : epeakE 1397 513 < (1 + (8 / 3) * (2 / 3) ^ 513) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1397) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1397) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1397 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 119 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 512) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 513) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 514) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 513) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m513 {s : ℕ} (hs : 1397 ≤ s) :
    epeakE s 513 < (1 + (8 / 3) * (2 / 3) ^ 513) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m513

theorem dc_neg_of_ge_m513 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 513)) / 16 + G / (64 * 3 ^ 513))
        + epeakE s 513)
    (hs : 1397 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m513

theorem threshold_m514 : epeakE 1400 514 < (1 + (8 / 3) * (2 / 3) ^ 514) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1400) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1400) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1400 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 513) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 514) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 515) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 514) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m514 {s : ℕ} (hs : 1400 ≤ s) :
    epeakE s 514 < (1 + (8 / 3) * (2 / 3) ^ 514) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m514

theorem dc_neg_of_ge_m514 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 514)) / 16 + G / (64 * 3 ^ 514))
        + epeakE s 514)
    (hs : 1400 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m514

theorem threshold_m515 : epeakE 1402 515 < (1 + (8 / 3) * (2 / 3) ^ 515) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1402) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1402) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1402 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 514) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 515) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 516) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 515) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m515 {s : ℕ} (hs : 1402 ≤ s) :
    epeakE s 515 < (1 + (8 / 3) * (2 / 3) ^ 515) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m515

theorem dc_neg_of_ge_m515 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 515)) / 16 + G / (64 * 3 ^ 515))
        + epeakE s 515)
    (hs : 1402 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m515

theorem threshold_m516 : epeakE 1405 516 < (1 + (8 / 3) * (2 / 3) ^ 516) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1405) = ((108 / 125 : ℝ) ^ 128) ^ 10 * (108 / 125 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1405) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1405 + 2)) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 515) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 516) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 517) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 516) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m516 {s : ℕ} (hs : 1405 ≤ s) :
    epeakE s 516 < (1 + (8 / 3) * (2 / 3) ^ 516) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m516

theorem dc_neg_of_ge_m516 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 516)) / 16 + G / (64 * 3 ^ 516))
        + epeakE s 516)
    (hs : 1405 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m516

theorem threshold_m517 : epeakE 1408 517 < (1 + (8 / 3) * (2 / 3) ^ 517) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1408) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1408) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1408 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 516) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 517) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 518) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 517) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m517 {s : ℕ} (hs : 1408 ≤ s) :
    epeakE s 517 < (1 + (8 / 3) * (2 / 3) ^ 517) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m517

theorem dc_neg_of_ge_m517 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 517)) / 16 + G / (64 * 3 ^ 517))
        + epeakE s 517)
    (hs : 1408 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m517

theorem threshold_m518 : epeakE 1410 518 < (1 + (8 / 3) * (2 / 3) ^ 518) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1410) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1410) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1410 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 517) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 518) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 519) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 518) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m518 {s : ℕ} (hs : 1410 ≤ s) :
    epeakE s 518 < (1 + (8 / 3) * (2 / 3) ^ 518) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m518

theorem dc_neg_of_ge_m518 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 518)) / 16 + G / (64 * 3 ^ 518))
        + epeakE s 518)
    (hs : 1410 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m518

theorem threshold_m519 : epeakE 1413 519 < (1 + (8 / 3) * (2 / 3) ^ 519) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1413) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1413) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1413 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 518) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 519) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 520) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 519) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m519 {s : ℕ} (hs : 1413 ≤ s) :
    epeakE s 519 < (1 + (8 / 3) * (2 / 3) ^ 519) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m519

theorem dc_neg_of_ge_m519 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 519)) / 16 + G / (64 * 3 ^ 519))
        + epeakE s 519)
    (hs : 1413 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m519

end CollatzConjecture.EPeakDcThresholdsExt64
