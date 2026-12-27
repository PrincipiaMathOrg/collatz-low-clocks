import Collatz.Community.Ledger.EPeakDcThresholdsExt185

-- dc thresholds, importing landed Ext185. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt197

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1576 : epeakE 4277 1576 < (1 + (8 / 3) * (2 / 3) ^ 1576) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4277) = ((((108 / 125 : ℝ))) ^ 128) ^ 33 * (((108 / 125 : ℝ))) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4277) = ((((2 / 3 : ℝ))) ^ 128) ^ 33 * (((2 / 3 : ℝ))) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4277 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1575) = ((((2 : ℝ))) ^ 128) ^ 12 * (((2 : ℝ))) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1576) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1577) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1576) = ((((2 / 3 : ℝ))) ^ 128) ^ 12 * (((2 / 3 : ℝ))) ^ 40 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1576 {s : ℕ} (hs : 4277 ≤ s) :
    epeakE s 1576 < (1 + (8 / 3) * (2 / 3) ^ 1576) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1576
theorem dc_neg_of_ge_m1576 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1576)) / 16 + G / (64 * 3 ^ 1576)) + epeakE s 1576)
    (hs : 4277 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1576


theorem threshold_m1577 : epeakE 4280 1577 < (1 + (8 / 3) * (2 / 3) ^ 1577) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4280) = ((((108 / 125 : ℝ))) ^ 128) ^ 33 * (((108 / 125 : ℝ))) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4280) = ((((2 / 3 : ℝ))) ^ 128) ^ 33 * (((2 / 3 : ℝ))) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4280 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1576) = ((((2 : ℝ))) ^ 128) ^ 12 * (((2 : ℝ))) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1577) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1578) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1577) = ((((2 / 3 : ℝ))) ^ 128) ^ 12 * (((2 / 3 : ℝ))) ^ 41 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1577 {s : ℕ} (hs : 4280 ≤ s) :
    epeakE s 1577 < (1 + (8 / 3) * (2 / 3) ^ 1577) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1577
theorem dc_neg_of_ge_m1577 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1577)) / 16 + G / (64 * 3 ^ 1577)) + epeakE s 1577)
    (hs : 4280 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1577


theorem threshold_m1578 : epeakE 4282 1578 < (1 + (8 / 3) * (2 / 3) ^ 1578) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4282) = ((((108 / 125 : ℝ))) ^ 128) ^ 33 * (((108 / 125 : ℝ))) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4282) = ((((2 / 3 : ℝ))) ^ 128) ^ 33 * (((2 / 3 : ℝ))) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4282 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1577) = ((((2 : ℝ))) ^ 128) ^ 12 * (((2 : ℝ))) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1578) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1579) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1578) = ((((2 / 3 : ℝ))) ^ 128) ^ 12 * (((2 / 3 : ℝ))) ^ 42 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1578 {s : ℕ} (hs : 4282 ≤ s) :
    epeakE s 1578 < (1 + (8 / 3) * (2 / 3) ^ 1578) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1578
theorem dc_neg_of_ge_m1578 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1578)) / 16 + G / (64 * 3 ^ 1578)) + epeakE s 1578)
    (hs : 4282 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1578


theorem threshold_m1579 : epeakE 4285 1579 < (1 + (8 / 3) * (2 / 3) ^ 1579) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4285) = ((((108 / 125 : ℝ))) ^ 128) ^ 33 * (((108 / 125 : ℝ))) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4285) = ((((2 / 3 : ℝ))) ^ 128) ^ 33 * (((2 / 3 : ℝ))) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4285 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1578) = ((((2 : ℝ))) ^ 128) ^ 12 * (((2 : ℝ))) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1579) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1580) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1579) = ((((2 / 3 : ℝ))) ^ 128) ^ 12 * (((2 / 3 : ℝ))) ^ 43 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1579 {s : ℕ} (hs : 4285 ≤ s) :
    epeakE s 1579 < (1 + (8 / 3) * (2 / 3) ^ 1579) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1579
theorem dc_neg_of_ge_m1579 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1579)) / 16 + G / (64 * 3 ^ 1579)) + epeakE s 1579)
    (hs : 4285 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1579


theorem threshold_m1580 : epeakE 4288 1580 < (1 + (8 / 3) * (2 / 3) ^ 1580) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4288) = ((((108 / 125 : ℝ))) ^ 128) ^ 33 * (((108 / 125 : ℝ))) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4288) = ((((2 / 3 : ℝ))) ^ 128) ^ 33 * (((2 / 3 : ℝ))) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4288 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1579) = ((((2 : ℝ))) ^ 128) ^ 12 * (((2 : ℝ))) ^ 43 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1580) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1581) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1580) = ((((2 / 3 : ℝ))) ^ 128) ^ 12 * (((2 / 3 : ℝ))) ^ 44 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1580 {s : ℕ} (hs : 4288 ≤ s) :
    epeakE s 1580 < (1 + (8 / 3) * (2 / 3) ^ 1580) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1580
theorem dc_neg_of_ge_m1580 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1580)) / 16 + G / (64 * 3 ^ 1580)) + epeakE s 1580)
    (hs : 4288 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1580


theorem threshold_m1581 : epeakE 4291 1581 < (1 + (8 / 3) * (2 / 3) ^ 1581) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4291) = ((((108 / 125 : ℝ))) ^ 128) ^ 33 * (((108 / 125 : ℝ))) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4291) = ((((2 / 3 : ℝ))) ^ 128) ^ 33 * (((2 / 3 : ℝ))) ^ 67 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4291 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1580) = ((((2 : ℝ))) ^ 128) ^ 12 * (((2 : ℝ))) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1581) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1582) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1581) = ((((2 / 3 : ℝ))) ^ 128) ^ 12 * (((2 / 3 : ℝ))) ^ 45 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1581 {s : ℕ} (hs : 4291 ≤ s) :
    epeakE s 1581 < (1 + (8 / 3) * (2 / 3) ^ 1581) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1581
theorem dc_neg_of_ge_m1581 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1581)) / 16 + G / (64 * 3 ^ 1581)) + epeakE s 1581)
    (hs : 4291 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1581


theorem threshold_m1582 : epeakE 4293 1582 < (1 + (8 / 3) * (2 / 3) ^ 1582) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4293) = ((((108 / 125 : ℝ))) ^ 128) ^ 33 * (((108 / 125 : ℝ))) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4293) = ((((2 / 3 : ℝ))) ^ 128) ^ 33 * (((2 / 3 : ℝ))) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4293 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1581) = ((((2 : ℝ))) ^ 128) ^ 12 * (((2 : ℝ))) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1582) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1583) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1582) = ((((2 / 3 : ℝ))) ^ 128) ^ 12 * (((2 / 3 : ℝ))) ^ 46 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1582 {s : ℕ} (hs : 4293 ≤ s) :
    epeakE s 1582 < (1 + (8 / 3) * (2 / 3) ^ 1582) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1582
theorem dc_neg_of_ge_m1582 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1582)) / 16 + G / (64 * 3 ^ 1582)) + epeakE s 1582)
    (hs : 4293 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1582


theorem threshold_m1583 : epeakE 4296 1583 < (1 + (8 / 3) * (2 / 3) ^ 1583) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4296) = ((((108 / 125 : ℝ))) ^ 128) ^ 33 * (((108 / 125 : ℝ))) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4296) = ((((2 / 3 : ℝ))) ^ 128) ^ 33 * (((2 / 3 : ℝ))) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4296 + 2)) = ((2 : ℝ) ^ 128) ^ 33 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1582) = ((((2 : ℝ))) ^ 128) ^ 12 * (((2 : ℝ))) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1583) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1584) = ((((3 : ℝ))) ^ 128) ^ 12 * (((3 : ℝ))) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1583) = ((((2 / 3 : ℝ))) ^ 128) ^ 12 * (((2 / 3 : ℝ))) ^ 47 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1583 {s : ℕ} (hs : 4296 ≤ s) :
    epeakE s 1583 < (1 + (8 / 3) * (2 / 3) ^ 1583) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1583
theorem dc_neg_of_ge_m1583 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1583)) / 16 + G / (64 * 3 ^ 1583)) + epeakE s 1583)
    (hs : 4296 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1583


end CollatzConjecture.EPeakDcThresholdsExt197
