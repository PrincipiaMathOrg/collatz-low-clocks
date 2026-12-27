import Collatz.Community.Ledger.EPeakDcThresholdsExt55

/- [lean-e] dc sign thresholds m=456..463 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext55 (Ext56 held by bradley unlanded; deviation from specified import, statements unchanged); proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt57

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m456 : epeakE 1242 456 < (1 + (8 / 3) * (2 / 3) ^ 456) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1242) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1242) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1242 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 455) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 456) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 457) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 456) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m456 {s : ℕ} (hs : 1242 ≤ s) :
    epeakE s 456 < (1 + (8 / 3) * (2 / 3) ^ 456) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m456

theorem dc_neg_of_ge_m456 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 456)) / 16 + G / (64 * 3 ^ 456))
        + epeakE s 456)
    (hs : 1242 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m456

theorem threshold_m457 : epeakE 1245 457 < (1 + (8 / 3) * (2 / 3) ^ 457) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1245) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1245) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1245 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 456) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 457) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 458) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 457) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m457 {s : ℕ} (hs : 1245 ≤ s) :
    epeakE s 457 < (1 + (8 / 3) * (2 / 3) ^ 457) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m457

theorem dc_neg_of_ge_m457 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 457)) / 16 + G / (64 * 3 ^ 457))
        + epeakE s 457)
    (hs : 1245 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m457

theorem threshold_m458 : epeakE 1248 458 < (1 + (8 / 3) * (2 / 3) ^ 458) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1248) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1248) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1248 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 457) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 458) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 459) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 458) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m458 {s : ℕ} (hs : 1248 ≤ s) :
    epeakE s 458 < (1 + (8 / 3) * (2 / 3) ^ 458) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m458

theorem dc_neg_of_ge_m458 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 458)) / 16 + G / (64 * 3 ^ 458))
        + epeakE s 458)
    (hs : 1248 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m458

theorem threshold_m459 : epeakE 1251 459 < (1 + (8 / 3) * (2 / 3) ^ 459) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1251) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1251) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1251 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 458) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 459) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 460) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 459) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m459 {s : ℕ} (hs : 1251 ≤ s) :
    epeakE s 459 < (1 + (8 / 3) * (2 / 3) ^ 459) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m459

theorem dc_neg_of_ge_m459 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 459)) / 16 + G / (64 * 3 ^ 459))
        + epeakE s 459)
    (hs : 1251 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m459

theorem threshold_m460 : epeakE 1253 460 < (1 + (8 / 3) * (2 / 3) ^ 460) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1253) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1253) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1253 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 459) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 460) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 461) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 460) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m460 {s : ℕ} (hs : 1253 ≤ s) :
    epeakE s 460 < (1 + (8 / 3) * (2 / 3) ^ 460) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m460

theorem dc_neg_of_ge_m460 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 460)) / 16 + G / (64 * 3 ^ 460))
        + epeakE s 460)
    (hs : 1253 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m460

theorem threshold_m461 : epeakE 1256 461 < (1 + (8 / 3) * (2 / 3) ^ 461) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1256) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1256) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1256 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 460) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 461) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 462) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 461) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m461 {s : ℕ} (hs : 1256 ≤ s) :
    epeakE s 461 < (1 + (8 / 3) * (2 / 3) ^ 461) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m461

theorem dc_neg_of_ge_m461 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 461)) / 16 + G / (64 * 3 ^ 461))
        + epeakE s 461)
    (hs : 1256 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m461

theorem threshold_m462 : epeakE 1259 462 < (1 + (8 / 3) * (2 / 3) ^ 462) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1259) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1259) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1259 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 461) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 462) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 463) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 462) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m462 {s : ℕ} (hs : 1259 ≤ s) :
    epeakE s 462 < (1 + (8 / 3) * (2 / 3) ^ 462) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m462

theorem dc_neg_of_ge_m462 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 462)) / 16 + G / (64 * 3 ^ 462))
        + epeakE s 462)
    (hs : 1259 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m462

theorem threshold_m463 : epeakE 1261 463 < (1 + (8 / 3) * (2 / 3) ^ 463) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1261) = ((108 / 125 : ℝ) ^ 128) ^ 9 * (108 / 125 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1261) = ((2 / 3 : ℝ) ^ 128) ^ 9 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1261 + 2)) = ((2 : ℝ) ^ 128) ^ 9 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 462) = ((2 : ℝ) ^ 128) ^ 3 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 463) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 464) = ((3 : ℝ) ^ 128) ^ 3 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 463) = ((2 / 3 : ℝ) ^ 128) ^ 3 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m463 {s : ℕ} (hs : 1261 ≤ s) :
    epeakE s 463 < (1 + (8 / 3) * (2 / 3) ^ 463) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m463

theorem dc_neg_of_ge_m463 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 463)) / 16 + G / (64 * 3 ^ 463))
        + epeakE s 463)
    (hs : 1261 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m463

end CollatzConjecture.EPeakDcThresholdsExt57
