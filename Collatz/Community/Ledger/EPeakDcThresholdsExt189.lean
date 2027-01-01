import Collatz.Community.Ledger.EPeakDcThresholdsExt184

/- [lean-e] dc sign thresholds m=1512..1519 (minimal s1 exact-verified in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt189

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1512 : epeakE 4104 1512 < (1 + (8 / 3) * (2 / 3) ^ 1512) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4104) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4104) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4104 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1511) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1512) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1513) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1512) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1512 {s : ℕ} (hs : 4104 ≤ s) :
    epeakE s 1512 < (1 + (8 / 3) * (2 / 3) ^ 1512) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1512

theorem dc_neg_of_ge_m1512 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1512)) / 16 + G / (64 * 3 ^ 1512))
        + epeakE s 1512)
    (hs : 4104 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1512

theorem threshold_m1513 : epeakE 4106 1513 < (1 + (8 / 3) * (2 / 3) ^ 1513) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4106) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4106) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4106 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1512) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1513) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1514) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1513) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1513 {s : ℕ} (hs : 4106 ≤ s) :
    epeakE s 1513 < (1 + (8 / 3) * (2 / 3) ^ 1513) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1513

theorem dc_neg_of_ge_m1513 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1513)) / 16 + G / (64 * 3 ^ 1513))
        + epeakE s 1513)
    (hs : 4106 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1513

theorem threshold_m1514 : epeakE 4109 1514 < (1 + (8 / 3) * (2 / 3) ^ 1514) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4109) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4109) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4109 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1513) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1514) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1515) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1514) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1514 {s : ℕ} (hs : 4109 ≤ s) :
    epeakE s 1514 < (1 + (8 / 3) * (2 / 3) ^ 1514) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1514

theorem dc_neg_of_ge_m1514 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1514)) / 16 + G / (64 * 3 ^ 1514))
        + epeakE s 1514)
    (hs : 4109 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1514

theorem threshold_m1515 : epeakE 4112 1515 < (1 + (8 / 3) * (2 / 3) ^ 1515) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4112) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4112) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4112 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1514) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1515) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1516) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1515) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1515 {s : ℕ} (hs : 4112 ≤ s) :
    epeakE s 1515 < (1 + (8 / 3) * (2 / 3) ^ 1515) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1515

theorem dc_neg_of_ge_m1515 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1515)) / 16 + G / (64 * 3 ^ 1515))
        + epeakE s 1515)
    (hs : 4112 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1515

theorem threshold_m1516 : epeakE 4115 1516 < (1 + (8 / 3) * (2 / 3) ^ 1516) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4115) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4115) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4115 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1515) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1516) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1517) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1516) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1516 {s : ℕ} (hs : 4115 ≤ s) :
    epeakE s 1516 < (1 + (8 / 3) * (2 / 3) ^ 1516) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1516

theorem dc_neg_of_ge_m1516 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1516)) / 16 + G / (64 * 3 ^ 1516))
        + epeakE s 1516)
    (hs : 4115 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1516

theorem threshold_m1517 : epeakE 4117 1517 < (1 + (8 / 3) * (2 / 3) ^ 1517) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4117) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4117) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4117 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1516) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1517) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1518) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1517) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1517 {s : ℕ} (hs : 4117 ≤ s) :
    epeakE s 1517 < (1 + (8 / 3) * (2 / 3) ^ 1517) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1517

theorem dc_neg_of_ge_m1517 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1517)) / 16 + G / (64 * 3 ^ 1517))
        + epeakE s 1517)
    (hs : 4117 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1517

theorem threshold_m1518 : epeakE 4120 1518 < (1 + (8 / 3) * (2 / 3) ^ 1518) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4120) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4120) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4120 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1517) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1518) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1519) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1518) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1518 {s : ℕ} (hs : 4120 ≤ s) :
    epeakE s 1518 < (1 + (8 / 3) * (2 / 3) ^ 1518) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1518

theorem dc_neg_of_ge_m1518 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1518)) / 16 + G / (64 * 3 ^ 1518))
        + epeakE s 1518)
    (hs : 4120 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1518

theorem threshold_m1519 : epeakE 4123 1519 < (1 + (8 / 3) * (2 / 3) ^ 1519) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 4123) = ((108 / 125 : ℝ) ^ 128) ^ 32 * (108 / 125 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 4123) = ((2 / 3 : ℝ) ^ 128) ^ 32 * (2 / 3 : ℝ) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4123 + 2)) = ((2 : ℝ) ^ 128) ^ 32 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1518) = ((2 : ℝ) ^ 128) ^ 11 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1519) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1520) = ((3 : ℝ) ^ 128) ^ 11 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1519) = ((2 / 3 : ℝ) ^ 128) ^ 11 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1519 {s : ℕ} (hs : 4123 ≤ s) :
    epeakE s 1519 < (1 + (8 / 3) * (2 / 3) ^ 1519) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1519

theorem dc_neg_of_ge_m1519 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1519)) / 16 + G / (64 * 3 ^ 1519))
        + epeakE s 1519)
    (hs : 4123 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1519

end CollatzConjecture.EPeakDcThresholdsExt189
