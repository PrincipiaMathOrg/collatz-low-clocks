import Collatz.Community.Ledger.EPeakDcThresholdsExt294

-- [lean-e] dc sign thresholds m=2440..2447 (s1 as stated in part),
-- all-s corollaries and dc_neg consumers. Importing landed
-- EPeakDcThresholdsExt294; proof uses only epeakE + Ext2 lemmas.
-- B-B0/P and fac/dc identification NOT established. Collatz not proved.

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt305

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)


theorem threshold_m2440 : epeakE 6618 2440 < (1 + (8 / 3) * (2 / 3) ^ 2440) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6618) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 90 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6618) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6618 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2439) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 7 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2440) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2441) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2440) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 8 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2440 {s : ℕ} (hs : 6618 ≤ s) :
    epeakE s 2440 < (1 + (8 / 3) * (2 / 3) ^ 2440) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2440

theorem dc_neg_of_ge_m2440 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2440)) / 16 + G / (64 * 3 ^ 2440))
        + epeakE s 2440)
    (hs : 6618 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2440


theorem threshold_m2441 : epeakE 6621 2441 < (1 + (8 / 3) * (2 / 3) ^ 2441) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6621) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 93 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6621) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6621 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2440) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 8 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2441) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2442) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2441) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 9 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2441 {s : ℕ} (hs : 6621 ≤ s) :
    epeakE s 2441 < (1 + (8 / 3) * (2 / 3) ^ 2441) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2441

theorem dc_neg_of_ge_m2441 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2441)) / 16 + G / (64 * 3 ^ 2441))
        + epeakE s 2441)
    (hs : 6621 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2441


theorem threshold_m2442 : epeakE 6624 2442 < (1 + (8 / 3) * (2 / 3) ^ 2442) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6624) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 96 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6624) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6624 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2441) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 9 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2442) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2443) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2442) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 10 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2442 {s : ℕ} (hs : 6624 ≤ s) :
    epeakE s 2442 < (1 + (8 / 3) * (2 / 3) ^ 2442) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2442

theorem dc_neg_of_ge_m2442 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2442)) / 16 + G / (64 * 3 ^ 2442))
        + epeakE s 2442)
    (hs : 6624 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2442


theorem threshold_m2443 : epeakE 6626 2443 < (1 + (8 / 3) * (2 / 3) ^ 2443) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6626) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 98 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6626) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6626 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2442) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 10 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2443) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2444) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2443) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 11 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2443 {s : ℕ} (hs : 6626 ≤ s) :
    epeakE s 2443 < (1 + (8 / 3) * (2 / 3) ^ 2443) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2443

theorem dc_neg_of_ge_m2443 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2443)) / 16 + G / (64 * 3 ^ 2443))
        + epeakE s 2443)
    (hs : 6626 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2443


theorem threshold_m2444 : epeakE 6629 2444 < (1 + (8 / 3) * (2 / 3) ^ 2444) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6629) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6629) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6629 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2443) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 11 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2444) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2445) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2444) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 12 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2444 {s : ℕ} (hs : 6629 ≤ s) :
    epeakE s 2444 < (1 + (8 / 3) * (2 / 3) ^ 2444) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2444

theorem dc_neg_of_ge_m2444 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2444)) / 16 + G / (64 * 3 ^ 2444))
        + epeakE s 2444)
    (hs : 6629 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2444


theorem threshold_m2445 : epeakE 6632 2445 < (1 + (8 / 3) * (2 / 3) ^ 2445) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6632) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6632) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6632 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2444) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 12 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2445) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2446) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2445) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 13 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2445 {s : ℕ} (hs : 6632 ≤ s) :
    epeakE s 2445 < (1 + (8 / 3) * (2 / 3) ^ 2445) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2445

theorem dc_neg_of_ge_m2445 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2445)) / 16 + G / (64 * 3 ^ 2445))
        + epeakE s 2445)
    (hs : 6632 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2445


theorem threshold_m2446 : epeakE 6634 2446 < (1 + (8 / 3) * (2 / 3) ^ 2446) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6634) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6634) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6634 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2445) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 13 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2446) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2447) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2446) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 14 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2446 {s : ℕ} (hs : 6634 ≤ s) :
    epeakE s 2446 < (1 + (8 / 3) * (2 / 3) ^ 2446) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2446

theorem dc_neg_of_ge_m2446 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2446)) / 16 + G / (64 * 3 ^ 2446))
        + epeakE s 2446)
    (hs : 6634 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2446


theorem threshold_m2447 : epeakE 6637 2447 < (1 + (8 / 3) * (2 / 3) ^ 2447) / 16 := by
  rw [epeakE,
    show (((108 / 125 : ℝ)) ^ 6637) = (((108 / 125 : ℝ)) ^ 128) ^ 51 * ((108 / 125 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 6637) = (((2 / 3 : ℝ)) ^ 128) ^ 51 * ((2 / 3 : ℝ)) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (6637 + 2)) = ((2 : ℝ) ^ 128) ^ 51 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2446) = ((2 : ℝ) ^ 128) ^ 19 * (2 : ℝ) ^ 14 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2447) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2448) = ((3 : ℝ) ^ 128) ^ 19 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show (((2 / 3 : ℝ)) ^ 2447) = (((2 / 3 : ℝ)) ^ 128) ^ 19 * ((2 / 3 : ℝ)) ^ 15 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2447 {s : ℕ} (hs : 6637 ≤ s) :
    epeakE s 2447 < (1 + (8 / 3) * (2 / 3) ^ 2447) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2447

theorem dc_neg_of_ge_m2447 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2447)) / 16 + G / (64 * 3 ^ 2447))
        + epeakE s 2447)
    (hs : 6637 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2447


end CollatzConjecture.EPeakDcThresholdsExt305
