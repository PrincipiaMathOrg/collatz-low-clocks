import Collatz.Community.Ledger.EPeakDcThresholdsExt270

/- [lean-e] dc sign thresholds m=2400..2407 (minimal s1 exact-verified in part),
all-s corollaries and dc_neg consumers. B-B0/P and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt300

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2400 : epeakE 6510 2400 < (1 + (8 / 3) * (2 / 3) ^ 2400) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6510) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6510) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6510 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2399) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2400) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2401) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2400) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2400 {s : ℕ} (hs : 6510 ≤ s) :
    epeakE s 2400 < (1 + (8 / 3) * (2 / 3) ^ 2400) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2400

theorem dc_neg_of_ge_m2400 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2400)) / 16 + G / (64 * 3 ^ 2400))
        + epeakE s 2400)
    (hs : 6510 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2400

theorem threshold_m2401 : epeakE 6512 2401 < (1 + (8 / 3) * (2 / 3) ^ 2401) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6512) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6512) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6512 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2400) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2401) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2402) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2401) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2401 {s : ℕ} (hs : 6512 ≤ s) :
    epeakE s 2401 < (1 + (8 / 3) * (2 / 3) ^ 2401) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2401

theorem dc_neg_of_ge_m2401 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2401)) / 16 + G / (64 * 3 ^ 2401))
        + epeakE s 2401)
    (hs : 6512 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2401

theorem threshold_m2402 : epeakE 6515 2402 < (1 + (8 / 3) * (2 / 3) ^ 2402) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6515) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6515) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 115 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6515 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 117 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2401) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2402) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2403) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2402) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2402 {s : ℕ} (hs : 6515 ≤ s) :
    epeakE s 2402 < (1 + (8 / 3) * (2 / 3) ^ 2402) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2402

theorem dc_neg_of_ge_m2402 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2402)) / 16 + G / (64 * 3 ^ 2402))
        + epeakE s 2402)
    (hs : 6515 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2402

theorem threshold_m2403 : epeakE 6518 2403 < (1 + (8 / 3) * (2 / 3) ^ 2403) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6518) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6518) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 118 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6518 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 120 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2402) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2403) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2404) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2403) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2403 {s : ℕ} (hs : 6518 ≤ s) :
    epeakE s 2403 < (1 + (8 / 3) * (2 / 3) ^ 2403) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2403

theorem dc_neg_of_ge_m2403 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2403)) / 16 + G / (64 * 3 ^ 2403))
        + epeakE s 2403)
    (hs : 6518 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2403

theorem threshold_m2404 : epeakE 6521 2404 < (1 + (8 / 3) * (2 / 3) ^ 2404) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6521) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6521) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 121 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6521 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2403) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2404) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2405) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2404) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2404 {s : ℕ} (hs : 6521 ≤ s) :
    epeakE s 2404 < (1 + (8 / 3) * (2 / 3) ^ 2404) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2404

theorem dc_neg_of_ge_m2404 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2404)) / 16 + G / (64 * 3 ^ 2404))
        + epeakE s 2404)
    (hs : 6521 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2404

theorem threshold_m2405 : epeakE 6523 2405 < (1 + (8 / 3) * (2 / 3) ^ 2405) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6523) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6523) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 123 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6523 + 2)) = ((2 : ℝ) ^ 128) ^ 50 * (2 : ℝ) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2404) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2405) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2406) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2405) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2405 {s : ℕ} (hs : 6523 ≤ s) :
    epeakE s 2405 < (1 + (8 / 3) * (2 / 3) ^ 2405) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2405

theorem dc_neg_of_ge_m2405 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2405)) / 16 + G / (64 * 3 ^ 2405))
        + epeakE s 2405)
    (hs : 6523 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2405

theorem threshold_m2406 : epeakE 6526 2406 < (1 + (8 / 3) * (2 / 3) ^ 2406) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6526) = ((108 / 125 : ℝ) ^ 128) ^ 50 * (108 / 125 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6526) = ((2 / 3 : ℝ) ^ 128) ^ 50 * (2 / 3 : ℝ) ^ 126 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6526 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2405) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2406) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2407) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2406) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2406 {s : ℕ} (hs : 6526 ≤ s) :
    epeakE s 2406 < (1 + (8 / 3) * (2 / 3) ^ 2406) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2406

theorem dc_neg_of_ge_m2406 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2406)) / 16 + G / (64 * 3 ^ 2406))
        + epeakE s 2406)
    (hs : 6526 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2406

theorem threshold_m2407 : epeakE 6529 2407 < (1 + (8 / 3) * (2 / 3) ^ 2407) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 6529) = ((108 / 125 : ℝ) ^ 128) ^ 51 * (108 / 125 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 6529) = ((2 / 3 : ℝ) ^ 128) ^ 51 * (2 / 3 : ℝ) ^ 1 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6529 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 3 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2406) = ((2 : ℝ) ^ 128) ^ 18 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2407) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2408) = ((3 : ℝ) ^ 128) ^ 18 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2407) = ((2 / 3 : ℝ) ^ 128) ^ 18 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2407 {s : ℕ} (hs : 6529 ≤ s) :
    epeakE s 2407 < (1 + (8 / 3) * (2 / 3) ^ 2407) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2407

theorem dc_neg_of_ge_m2407 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2407)) / 16 + G / (64 * 3 ^ 2407))
        + epeakE s 2407)
    (hs : 6529 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2407

end CollatzConjecture.EPeakDcThresholdsExt300
