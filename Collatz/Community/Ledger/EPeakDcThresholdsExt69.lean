import Collatz.Community.Ledger.EPeakDcThresholdsExt67

/- [lean-e] dc sign thresholds m=552..559 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Ext68 unlanded, importing landed Ext67; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt69

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m552 : epeakE 1503 552 < (1 + (8 / 3) * (2 / 3) ^ 552) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1503) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1503) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1503 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 551) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 552) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 553) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 552) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m552 {s : ℕ} (hs : 1503 ≤ s) :
    epeakE s 552 < (1 + (8 / 3) * (2 / 3) ^ 552) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m552

theorem dc_neg_of_ge_m552 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 552)) / 16 + G / (64 * 3 ^ 552))
        + epeakE s 552)
    (hs : 1503 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m552

theorem threshold_m553 : epeakE 1505 553 < (1 + (8 / 3) * (2 / 3) ^ 553) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1505) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1505) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1505 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 552) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 553) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 554) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 553) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m553 {s : ℕ} (hs : 1505 ≤ s) :
    epeakE s 553 < (1 + (8 / 3) * (2 / 3) ^ 553) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m553

theorem dc_neg_of_ge_m553 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 553)) / 16 + G / (64 * 3 ^ 553))
        + epeakE s 553)
    (hs : 1505 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m553

theorem threshold_m554 : epeakE 1508 554 < (1 + (8 / 3) * (2 / 3) ^ 554) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1508) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1508) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1508 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 553) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 554) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 555) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 554) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m554 {s : ℕ} (hs : 1508 ≤ s) :
    epeakE s 554 < (1 + (8 / 3) * (2 / 3) ^ 554) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m554

theorem dc_neg_of_ge_m554 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 554)) / 16 + G / (64 * 3 ^ 554))
        + epeakE s 554)
    (hs : 1508 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m554

theorem threshold_m555 : epeakE 1511 555 < (1 + (8 / 3) * (2 / 3) ^ 555) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1511) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1511) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1511 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 554) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 555) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 556) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 555) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m555 {s : ℕ} (hs : 1511 ≤ s) :
    epeakE s 555 < (1 + (8 / 3) * (2 / 3) ^ 555) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m555

theorem dc_neg_of_ge_m555 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 555)) / 16 + G / (64 * 3 ^ 555))
        + epeakE s 555)
    (hs : 1511 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m555

theorem threshold_m556 : epeakE 1513 556 < (1 + (8 / 3) * (2 / 3) ^ 556) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1513) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1513) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1513 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 555) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 556) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 557) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 556) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m556 {s : ℕ} (hs : 1513 ≤ s) :
    epeakE s 556 < (1 + (8 / 3) * (2 / 3) ^ 556) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m556

theorem dc_neg_of_ge_m556 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 556)) / 16 + G / (64 * 3 ^ 556))
        + epeakE s 556)
    (hs : 1513 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m556

theorem threshold_m557 : epeakE 1516 557 < (1 + (8 / 3) * (2 / 3) ^ 557) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1516) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1516) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1516 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 556) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 557) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 558) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 557) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m557 {s : ℕ} (hs : 1516 ≤ s) :
    epeakE s 557 < (1 + (8 / 3) * (2 / 3) ^ 557) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m557

theorem dc_neg_of_ge_m557 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 557)) / 16 + G / (64 * 3 ^ 557))
        + epeakE s 557)
    (hs : 1516 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m557

theorem threshold_m558 : epeakE 1519 558 < (1 + (8 / 3) * (2 / 3) ^ 558) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1519) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1519) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1519 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 113 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 557) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 558) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 559) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 558) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m558 {s : ℕ} (hs : 1519 ≤ s) :
    epeakE s 558 < (1 + (8 / 3) * (2 / 3) ^ 558) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m558

theorem dc_neg_of_ge_m558 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 558)) / 16 + G / (64 * 3 ^ 558))
        + epeakE s 558)
    (hs : 1519 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m558

theorem threshold_m559 : epeakE 1522 559 < (1 + (8 / 3) * (2 / 3) ^ 559) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1522) = ((108 / 125 : ℝ) ^ 128) ^ 11 * (108 / 125 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1522) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1522 + 2)) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 558) = ((2 : ℝ) ^ 128) ^ 4 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 559) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 560) = ((3 : ℝ) ^ 128) ^ 4 * (3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 559) = ((2 / 3 : ℝ) ^ 128) ^ 4 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m559 {s : ℕ} (hs : 1522 ≤ s) :
    epeakE s 559 < (1 + (8 / 3) * (2 / 3) ^ 559) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m559

theorem dc_neg_of_ge_m559 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 559)) / 16 + G / (64 * 3 ^ 559))
        + epeakE s 559)
    (hs : 1522 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m559

end CollatzConjecture.EPeakDcThresholdsExt69
