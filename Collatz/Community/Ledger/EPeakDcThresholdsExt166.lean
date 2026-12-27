import Collatz.Community.Ledger.EPeakDcThresholdsExt162

-- dc thresholds, importing landed Ext162. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt166

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1328 : epeakE 3605 1328 < (1 + (8 / 3) * (2 / 3) ^ 1328) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3605) = ((((108 / 125 : ℝ))) ^ 128) ^ 28 * (((108 / 125 : ℝ))) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3605) = ((((2 / 3 : ℝ))) ^ 128) ^ 28 * (((2 / 3 : ℝ))) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3605 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1327) = ((((2 : ℝ))) ^ 128) ^ 10 * (((2 : ℝ))) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1328) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1329) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1328) = ((((2 / 3 : ℝ))) ^ 128) ^ 10 * (((2 / 3 : ℝ))) ^ 48 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1328 {s : ℕ} (hs : 3605 ≤ s) :
    epeakE s 1328 < (1 + (8 / 3) * (2 / 3) ^ 1328) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1328
theorem dc_neg_of_ge_m1328 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1328)) / 16 + G / (64 * 3 ^ 1328)) + epeakE s 1328)
    (hs : 3605 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1328


theorem threshold_m1329 : epeakE 3608 1329 < (1 + (8 / 3) * (2 / 3) ^ 1329) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3608) = ((((108 / 125 : ℝ))) ^ 128) ^ 28 * (((108 / 125 : ℝ))) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3608) = ((((2 / 3 : ℝ))) ^ 128) ^ 28 * (((2 / 3 : ℝ))) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3608 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 26 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1328) = ((((2 : ℝ))) ^ 128) ^ 10 * (((2 : ℝ))) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1329) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1330) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1329) = ((((2 / 3 : ℝ))) ^ 128) ^ 10 * (((2 / 3 : ℝ))) ^ 49 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1329 {s : ℕ} (hs : 3608 ≤ s) :
    epeakE s 1329 < (1 + (8 / 3) * (2 / 3) ^ 1329) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1329
theorem dc_neg_of_ge_m1329 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1329)) / 16 + G / (64 * 3 ^ 1329)) + epeakE s 1329)
    (hs : 3608 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1329


theorem threshold_m1330 : epeakE 3611 1330 < (1 + (8 / 3) * (2 / 3) ^ 1330) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3611) = ((((108 / 125 : ℝ))) ^ 128) ^ 28 * (((108 / 125 : ℝ))) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3611) = ((((2 / 3 : ℝ))) ^ 128) ^ 28 * (((2 / 3 : ℝ))) ^ 27 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3611 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1329) = ((((2 : ℝ))) ^ 128) ^ 10 * (((2 : ℝ))) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1330) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1331) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1330) = ((((2 / 3 : ℝ))) ^ 128) ^ 10 * (((2 / 3 : ℝ))) ^ 50 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1330 {s : ℕ} (hs : 3611 ≤ s) :
    epeakE s 1330 < (1 + (8 / 3) * (2 / 3) ^ 1330) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1330
theorem dc_neg_of_ge_m1330 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1330)) / 16 + G / (64 * 3 ^ 1330)) + epeakE s 1330)
    (hs : 3611 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1330


theorem threshold_m1331 : epeakE 3613 1331 < (1 + (8 / 3) * (2 / 3) ^ 1331) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3613) = ((((108 / 125 : ℝ))) ^ 128) ^ 28 * (((108 / 125 : ℝ))) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3613) = ((((2 / 3 : ℝ))) ^ 128) ^ 28 * (((2 / 3 : ℝ))) ^ 29 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3613 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1330) = ((((2 : ℝ))) ^ 128) ^ 10 * (((2 : ℝ))) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1331) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1332) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1331) = ((((2 / 3 : ℝ))) ^ 128) ^ 10 * (((2 / 3 : ℝ))) ^ 51 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1331 {s : ℕ} (hs : 3613 ≤ s) :
    epeakE s 1331 < (1 + (8 / 3) * (2 / 3) ^ 1331) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1331
theorem dc_neg_of_ge_m1331 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1331)) / 16 + G / (64 * 3 ^ 1331)) + epeakE s 1331)
    (hs : 3613 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1331


theorem threshold_m1332 : epeakE 3616 1332 < (1 + (8 / 3) * (2 / 3) ^ 1332) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3616) = ((((108 / 125 : ℝ))) ^ 128) ^ 28 * (((108 / 125 : ℝ))) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3616) = ((((2 / 3 : ℝ))) ^ 128) ^ 28 * (((2 / 3 : ℝ))) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3616 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1331) = ((((2 : ℝ))) ^ 128) ^ 10 * (((2 : ℝ))) ^ 51 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1332) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1333) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1332) = ((((2 / 3 : ℝ))) ^ 128) ^ 10 * (((2 / 3 : ℝ))) ^ 52 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1332 {s : ℕ} (hs : 3616 ≤ s) :
    epeakE s 1332 < (1 + (8 / 3) * (2 / 3) ^ 1332) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1332
theorem dc_neg_of_ge_m1332 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1332)) / 16 + G / (64 * 3 ^ 1332)) + epeakE s 1332)
    (hs : 3616 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1332


theorem threshold_m1333 : epeakE 3619 1333 < (1 + (8 / 3) * (2 / 3) ^ 1333) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3619) = ((((108 / 125 : ℝ))) ^ 128) ^ 28 * (((108 / 125 : ℝ))) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3619) = ((((2 / 3 : ℝ))) ^ 128) ^ 28 * (((2 / 3 : ℝ))) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3619 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1332) = ((((2 : ℝ))) ^ 128) ^ 10 * (((2 : ℝ))) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1333) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1334) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1333) = ((((2 / 3 : ℝ))) ^ 128) ^ 10 * (((2 / 3 : ℝ))) ^ 53 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1333 {s : ℕ} (hs : 3619 ≤ s) :
    epeakE s 1333 < (1 + (8 / 3) * (2 / 3) ^ 1333) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1333
theorem dc_neg_of_ge_m1333 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1333)) / 16 + G / (64 * 3 ^ 1333)) + epeakE s 1333)
    (hs : 3619 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1333


theorem threshold_m1334 : epeakE 3621 1334 < (1 + (8 / 3) * (2 / 3) ^ 1334) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3621) = ((((108 / 125 : ℝ))) ^ 128) ^ 28 * (((108 / 125 : ℝ))) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3621) = ((((2 / 3 : ℝ))) ^ 128) ^ 28 * (((2 / 3 : ℝ))) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3621 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1333) = ((((2 : ℝ))) ^ 128) ^ 10 * (((2 : ℝ))) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1334) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1335) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1334) = ((((2 / 3 : ℝ))) ^ 128) ^ 10 * (((2 / 3 : ℝ))) ^ 54 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1334 {s : ℕ} (hs : 3621 ≤ s) :
    epeakE s 1334 < (1 + (8 / 3) * (2 / 3) ^ 1334) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1334
theorem dc_neg_of_ge_m1334 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1334)) / 16 + G / (64 * 3 ^ 1334)) + epeakE s 1334)
    (hs : 3621 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1334


theorem threshold_m1335 : epeakE 3624 1335 < (1 + (8 / 3) * (2 / 3) ^ 1335) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 3624) = ((((108 / 125 : ℝ))) ^ 128) ^ 28 * (((108 / 125 : ℝ))) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 3624) = ((((2 / 3 : ℝ))) ^ 128) ^ 28 * (((2 / 3 : ℝ))) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3624 + 2)) = ((2 : ℝ) ^ 128) ^ 28 * (2 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1334) = ((((2 : ℝ))) ^ 128) ^ 10 * (((2 : ℝ))) ^ 54 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1335) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1336) = ((((3 : ℝ))) ^ 128) ^ 10 * (((3 : ℝ))) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1335) = ((((2 / 3 : ℝ))) ^ 128) ^ 10 * (((2 / 3 : ℝ))) ^ 55 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1335 {s : ℕ} (hs : 3624 ≤ s) :
    epeakE s 1335 < (1 + (8 / 3) * (2 / 3) ^ 1335) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1335
theorem dc_neg_of_ge_m1335 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1335)) / 16 + G / (64 * 3 ^ 1335)) + epeakE s 1335)
    (hs : 3624 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1335


end CollatzConjecture.EPeakDcThresholdsExt166
