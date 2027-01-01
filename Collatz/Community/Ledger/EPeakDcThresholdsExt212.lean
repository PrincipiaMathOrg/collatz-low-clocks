import Collatz.Community.Ledger.EPeakDcThresholdsExt204

-- dc thresholds, importing landed Ext204. B-B0/P fac/dc NOT established.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt212

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m1696 : epeakE 4602 1696 < (1 + (8 / 3) * (2 / 3) ^ 1696) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4602) = ((((108 / 125 : ℝ))) ^ 128) ^ 35 * (((108 / 125 : ℝ))) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4602) = ((((2 / 3 : ℝ))) ^ 128) ^ 35 * (((2 / 3 : ℝ))) ^ 122 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4602 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 124 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1695) = ((((2 : ℝ))) ^ 128) ^ 13 * (((2 : ℝ))) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1696) = ((((3 : ℝ))) ^ 128) ^ 13 * (((3 : ℝ))) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1697) = ((((3 : ℝ))) ^ 128) ^ 13 * (((3 : ℝ))) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1696) = ((((2 / 3 : ℝ))) ^ 128) ^ 13 * (((2 / 3 : ℝ))) ^ 32 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1696 {s : ℕ} (hs : 4602 ≤ s) :
    epeakE s 1696 < (1 + (8 / 3) * (2 / 3) ^ 1696) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1696
theorem dc_neg_of_ge_m1696 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1696)) / 16 + G / (64 * 3 ^ 1696)) + epeakE s 1696)
    (hs : 4602 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1696


theorem threshold_m1697 : epeakE 4605 1697 < (1 + (8 / 3) * (2 / 3) ^ 1697) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4605) = ((((108 / 125 : ℝ))) ^ 128) ^ 35 * (((108 / 125 : ℝ))) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4605) = ((((2 / 3 : ℝ))) ^ 128) ^ 35 * (((2 / 3 : ℝ))) ^ 125 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4605 + 2)) = ((2 : ℝ) ^ 128) ^ 35 * (2 : ℝ) ^ 127 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1696) = ((((2 : ℝ))) ^ 128) ^ 13 * (((2 : ℝ))) ^ 32 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1697) = ((((3 : ℝ))) ^ 128) ^ 13 * (((3 : ℝ))) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1698) = ((((3 : ℝ))) ^ 128) ^ 13 * (((3 : ℝ))) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1697) = ((((2 / 3 : ℝ))) ^ 128) ^ 13 * (((2 / 3 : ℝ))) ^ 33 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1697 {s : ℕ} (hs : 4605 ≤ s) :
    epeakE s 1697 < (1 + (8 / 3) * (2 / 3) ^ 1697) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1697
theorem dc_neg_of_ge_m1697 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1697)) / 16 + G / (64 * 3 ^ 1697)) + epeakE s 1697)
    (hs : 4605 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1697


theorem threshold_m1698 : epeakE 4608 1698 < (1 + (8 / 3) * (2 / 3) ^ 1698) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4608) = ((((108 / 125 : ℝ))) ^ 128) ^ 36 * (((108 / 125 : ℝ))) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4608) = ((((2 / 3 : ℝ))) ^ 128) ^ 36 * (((2 / 3 : ℝ))) ^ 0 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4608 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1697) = ((((2 : ℝ))) ^ 128) ^ 13 * (((2 : ℝ))) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1698) = ((((3 : ℝ))) ^ 128) ^ 13 * (((3 : ℝ))) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1699) = ((((3 : ℝ))) ^ 128) ^ 13 * (((3 : ℝ))) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1698) = ((((2 / 3 : ℝ))) ^ 128) ^ 13 * (((2 / 3 : ℝ))) ^ 34 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1698 {s : ℕ} (hs : 4608 ≤ s) :
    epeakE s 1698 < (1 + (8 / 3) * (2 / 3) ^ 1698) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1698
theorem dc_neg_of_ge_m1698 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1698)) / 16 + G / (64 * 3 ^ 1698)) + epeakE s 1698)
    (hs : 4608 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1698


theorem threshold_m1699 : epeakE 4610 1699 < (1 + (8 / 3) * (2 / 3) ^ 1699) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4610) = ((((108 / 125 : ℝ))) ^ 128) ^ 36 * (((108 / 125 : ℝ))) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4610) = ((((2 / 3 : ℝ))) ^ 128) ^ 36 * (((2 / 3 : ℝ))) ^ 2 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4610 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 4 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1698) = ((((2 : ℝ))) ^ 128) ^ 13 * (((2 : ℝ))) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1699) = ((((3 : ℝ))) ^ 128) ^ 13 * (((3 : ℝ))) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1700) = ((((3 : ℝ))) ^ 128) ^ 13 * (((3 : ℝ))) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1699) = ((((2 / 3 : ℝ))) ^ 128) ^ 13 * (((2 / 3 : ℝ))) ^ 35 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1699 {s : ℕ} (hs : 4610 ≤ s) :
    epeakE s 1699 < (1 + (8 / 3) * (2 / 3) ^ 1699) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1699
theorem dc_neg_of_ge_m1699 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1699)) / 16 + G / (64 * 3 ^ 1699)) + epeakE s 1699)
    (hs : 4610 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1699


theorem threshold_m1700 : epeakE 4613 1700 < (1 + (8 / 3) * (2 / 3) ^ 1700) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4613) = ((((108 / 125 : ℝ))) ^ 128) ^ 36 * (((108 / 125 : ℝ))) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4613) = ((((2 / 3 : ℝ))) ^ 128) ^ 36 * (((2 / 3 : ℝ))) ^ 5 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4613 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1699) = ((((2 : ℝ))) ^ 128) ^ 13 * (((2 : ℝ))) ^ 35 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1700) = ((((3 : ℝ))) ^ 128) ^ 13 * (((3 : ℝ))) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1701) = ((((3 : ℝ))) ^ 128) ^ 13 * (((3 : ℝ))) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1700) = ((((2 / 3 : ℝ))) ^ 128) ^ 13 * (((2 / 3 : ℝ))) ^ 36 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1700 {s : ℕ} (hs : 4613 ≤ s) :
    epeakE s 1700 < (1 + (8 / 3) * (2 / 3) ^ 1700) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1700
theorem dc_neg_of_ge_m1700 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1700)) / 16 + G / (64 * 3 ^ 1700)) + epeakE s 1700)
    (hs : 4613 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1700


theorem threshold_m1701 : epeakE 4616 1701 < (1 + (8 / 3) * (2 / 3) ^ 1701) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4616) = ((((108 / 125 : ℝ))) ^ 128) ^ 36 * (((108 / 125 : ℝ))) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4616) = ((((2 / 3 : ℝ))) ^ 128) ^ 36 * (((2 / 3 : ℝ))) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4616 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1700) = ((((2 : ℝ))) ^ 128) ^ 13 * (((2 : ℝ))) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1701) = ((((3 : ℝ))) ^ 128) ^ 13 * (((3 : ℝ))) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1702) = ((((3 : ℝ))) ^ 128) ^ 13 * (((3 : ℝ))) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1701) = ((((2 / 3 : ℝ))) ^ 128) ^ 13 * (((2 / 3 : ℝ))) ^ 37 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1701 {s : ℕ} (hs : 4616 ≤ s) :
    epeakE s 1701 < (1 + (8 / 3) * (2 / 3) ^ 1701) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1701
theorem dc_neg_of_ge_m1701 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1701)) / 16 + G / (64 * 3 ^ 1701)) + epeakE s 1701)
    (hs : 4616 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1701


theorem threshold_m1702 : epeakE 4618 1702 < (1 + (8 / 3) * (2 / 3) ^ 1702) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4618) = ((((108 / 125 : ℝ))) ^ 128) ^ 36 * (((108 / 125 : ℝ))) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4618) = ((((2 / 3 : ℝ))) ^ 128) ^ 36 * (((2 / 3 : ℝ))) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4618 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1701) = ((((2 : ℝ))) ^ 128) ^ 13 * (((2 : ℝ))) ^ 37 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1702) = ((((3 : ℝ))) ^ 128) ^ 13 * (((3 : ℝ))) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1703) = ((((3 : ℝ))) ^ 128) ^ 13 * (((3 : ℝ))) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1702) = ((((2 / 3 : ℝ))) ^ 128) ^ 13 * (((2 / 3 : ℝ))) ^ 38 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1702 {s : ℕ} (hs : 4618 ≤ s) :
    epeakE s 1702 < (1 + (8 / 3) * (2 / 3) ^ 1702) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1702
theorem dc_neg_of_ge_m1702 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1702)) / 16 + G / (64 * 3 ^ 1702)) + epeakE s 1702)
    (hs : 4618 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1702


theorem threshold_m1703 : epeakE 4621 1703 < (1 + (8 / 3) * (2 / 3) ^ 1703) / 16 := by
  rw [epeakE,
    show ((((108 / 125 : ℝ))) ^ 4621) = ((((108 / 125 : ℝ))) ^ 128) ^ 36 * (((108 / 125 : ℝ))) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 4621) = ((((2 / 3 : ℝ))) ^ 128) ^ 36 * (((2 / 3 : ℝ))) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (4621 + 2)) = ((2 : ℝ) ^ 128) ^ 36 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((((2 : ℝ))) ^ 1702) = ((((2 : ℝ))) ^ 128) ^ 13 * (((2 : ℝ))) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1703) = ((((3 : ℝ))) ^ 128) ^ 13 * (((3 : ℝ))) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((((3 : ℝ))) ^ 1704) = ((((3 : ℝ))) ^ 128) ^ 13 * (((3 : ℝ))) ^ 40 by rw [← pow_mul, ← pow_add],
    show ((((2 / 3 : ℝ))) ^ 1703) = ((((2 / 3 : ℝ))) ^ 128) ^ 13 * (((2 / 3 : ℝ))) ^ 39 by rw [← pow_mul, ← pow_add]]
  norm_num
theorem epeakE_lt_of_ge_m1703 {s : ℕ} (hs : 4621 ≤ s) :
    epeakE s 1703 < (1 + (8 / 3) * (2 / 3) ^ 1703) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1703
theorem dc_neg_of_ge_m1703 {s delta : ℕ} {G dc : ℝ} (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1703)) / 16 + G / (64 * 3 ^ 1703)) + epeakE s 1703)
    (hs : 4621 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1703


end CollatzConjecture.EPeakDcThresholdsExt212
