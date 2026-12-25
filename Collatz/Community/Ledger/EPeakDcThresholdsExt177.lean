import Collatz.Community.Ledger.EPeakDcThresholdsExt166

-- dc thresholds, importing landed Ext166. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt177

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1416 : epeakE 3844 1416 < (1 + (8 / 3) * (2 / 3) ^ 1416) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3844) = ((((108 / 125 : ℝ))) ^ 128) ^ 30 * (((108 / 125 : ℝ))) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3844) = ((((2 / 3 : ℝ))) ^ 128) ^ 30 * (((2 / 3 : ℝ))) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3844 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1415) = ((((2 : ℝ))) ^ 128) ^ 11 * (((2 : ℝ))) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1416) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1417) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1416) = ((((2 / 3 : ℝ))) ^ 128) ^ 11 * (((2 / 3 : ℝ))) ^ 8 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1416 {s : ℕ} (hs : 3844 ≤ s) :
    epeakE s 1416 < (1 + (8 / 3) * (2 / 3) ^ 1416) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1416
theorem dc_neg_of_ge_m1416 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1416)) / 16 + G / (64 * 3 ^ 1416)) + epeakE s 1416)
    (hs : 3844 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1416


theorem threshold_m1417 : epeakE 3846 1417 < (1 + (8 / 3) * (2 / 3) ^ 1417) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3846) = ((((108 / 125 : ℝ))) ^ 128) ^ 30 * (((108 / 125 : ℝ))) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3846) = ((((2 / 3 : ℝ))) ^ 128) ^ 30 * (((2 / 3 : ℝ))) ^ 6 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3846 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1416) = ((((2 : ℝ))) ^ 128) ^ 11 * (((2 : ℝ))) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1417) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1418) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1417) = ((((2 / 3 : ℝ))) ^ 128) ^ 11 * (((2 / 3 : ℝ))) ^ 9 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1417 {s : ℕ} (hs : 3846 ≤ s) :
    epeakE s 1417 < (1 + (8 / 3) * (2 / 3) ^ 1417) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1417
theorem dc_neg_of_ge_m1417 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1417)) / 16 + G / (64 * 3 ^ 1417)) + epeakE s 1417)
    (hs : 3846 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1417


theorem threshold_m1418 : epeakE 3849 1418 < (1 + (8 / 3) * (2 / 3) ^ 1418) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3849) = ((((108 / 125 : ℝ))) ^ 128) ^ 30 * (((108 / 125 : ℝ))) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3849) = ((((2 / 3 : ℝ))) ^ 128) ^ 30 * (((2 / 3 : ℝ))) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3849 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1417) = ((((2 : ℝ))) ^ 128) ^ 11 * (((2 : ℝ))) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1418) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1419) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1418) = ((((2 / 3 : ℝ))) ^ 128) ^ 11 * (((2 / 3 : ℝ))) ^ 10 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1418 {s : ℕ} (hs : 3849 ≤ s) :
    epeakE s 1418 < (1 + (8 / 3) * (2 / 3) ^ 1418) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1418
theorem dc_neg_of_ge_m1418 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1418)) / 16 + G / (64 * 3 ^ 1418)) + epeakE s 1418)
    (hs : 3849 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1418


theorem threshold_m1419 : epeakE 3852 1419 < (1 + (8 / 3) * (2 / 3) ^ 1419) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3852) = ((((108 / 125 : ℝ))) ^ 128) ^ 30 * (((108 / 125 : ℝ))) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3852) = ((((2 / 3 : ℝ))) ^ 128) ^ 30 * (((2 / 3 : ℝ))) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3852 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1418) = ((((2 : ℝ))) ^ 128) ^ 11 * (((2 : ℝ))) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1419) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1420) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1419) = ((((2 / 3 : ℝ))) ^ 128) ^ 11 * (((2 / 3 : ℝ))) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1419 {s : ℕ} (hs : 3852 ≤ s) :
    epeakE s 1419 < (1 + (8 / 3) * (2 / 3) ^ 1419) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1419
theorem dc_neg_of_ge_m1419 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1419)) / 16 + G / (64 * 3 ^ 1419)) + epeakE s 1419)
    (hs : 3852 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1419


theorem threshold_m1420 : epeakE 3854 1420 < (1 + (8 / 3) * (2 / 3) ^ 1420) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3854) = ((((108 / 125 : ℝ))) ^ 128) ^ 30 * (((108 / 125 : ℝ))) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3854) = ((((2 / 3 : ℝ))) ^ 128) ^ 30 * (((2 / 3 : ℝ))) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3854 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1419) = ((((2 : ℝ))) ^ 128) ^ 11 * (((2 : ℝ))) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1420) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1421) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1420) = ((((2 / 3 : ℝ))) ^ 128) ^ 11 * (((2 / 3 : ℝ))) ^ 12 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1420 {s : ℕ} (hs : 3854 ≤ s) :
    epeakE s 1420 < (1 + (8 / 3) * (2 / 3) ^ 1420) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1420
theorem dc_neg_of_ge_m1420 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1420)) / 16 + G / (64 * 3 ^ 1420)) + epeakE s 1420)
    (hs : 3854 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1420


theorem threshold_m1421 : epeakE 3857 1421 < (1 + (8 / 3) * (2 / 3) ^ 1421) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3857) = ((((108 / 125 : ℝ))) ^ 128) ^ 30 * (((108 / 125 : ℝ))) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3857) = ((((2 / 3 : ℝ))) ^ 128) ^ 30 * (((2 / 3 : ℝ))) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3857 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1420) = ((((2 : ℝ))) ^ 128) ^ 11 * (((2 : ℝ))) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1421) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1422) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1421) = ((((2 / 3 : ℝ))) ^ 128) ^ 11 * (((2 / 3 : ℝ))) ^ 13 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1421 {s : ℕ} (hs : 3857 ≤ s) :
    epeakE s 1421 < (1 + (8 / 3) * (2 / 3) ^ 1421) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1421
theorem dc_neg_of_ge_m1421 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1421)) / 16 + G / (64 * 3 ^ 1421)) + epeakE s 1421)
    (hs : 3857 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1421


theorem threshold_m1422 : epeakE 3860 1422 < (1 + (8 / 3) * (2 / 3) ^ 1422) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3860) = ((((108 / 125 : ℝ))) ^ 128) ^ 30 * (((108 / 125 : ℝ))) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3860) = ((((2 / 3 : ℝ))) ^ 128) ^ 30 * (((2 / 3 : ℝ))) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3860 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1421) = ((((2 : ℝ))) ^ 128) ^ 11 * (((2 : ℝ))) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1422) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1423) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1422) = ((((2 / 3 : ℝ))) ^ 128) ^ 11 * (((2 / 3 : ℝ))) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1422 {s : ℕ} (hs : 3860 ≤ s) :
    epeakE s 1422 < (1 + (8 / 3) * (2 / 3) ^ 1422) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1422
theorem dc_neg_of_ge_m1422 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1422)) / 16 + G / (64 * 3 ^ 1422)) + epeakE s 1422)
    (hs : 3860 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1422


theorem threshold_m1423 : epeakE 3863 1423 < (1 + (8 / 3) * (2 / 3) ^ 1423) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3863) = ((((108 / 125 : ℝ))) ^ 128) ^ 30 * (((108 / 125 : ℝ))) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3863) = ((((2 / 3 : ℝ))) ^ 128) ^ 30 * (((2 / 3 : ℝ))) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3863 + 2)) = ((2 : ℝ) ^ 128) ^ 30 * (2 : ℝ) ^ 25 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1422) = ((((2 : ℝ))) ^ 128) ^ 11 * (((2 : ℝ))) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1423) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1424) = ((((3 : ℝ))) ^ 128) ^ 11 * (((3 : ℝ))) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1423) = ((((2 / 3 : ℝ))) ^ 128) ^ 11 * (((2 / 3 : ℝ))) ^ 15 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1423 {s : ℕ} (hs : 3863 ≤ s) :
    epeakE s 1423 < (1 + (8 / 3) * (2 / 3) ^ 1423) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1423
theorem dc_neg_of_ge_m1423 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1423)) / 16 + G / (64 * 3 ^ 1423)) + epeakE s 1423)
    (hs : 3863 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1423


end CollatzConjecture.EPeakDcThresholdsExt177
