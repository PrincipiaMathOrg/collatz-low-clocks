import Collatz.Community.Ledger.EPeakDcThresholdsExt168

/- [lean-e] dc sign thresholds m=1384..1391 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext169-172 held unlanded at claim time, imports landed Ext168 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt173

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1384 : epeakE 3757 1384 < (1 + (8 / 3) * (2 / 3) ^ 1384) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3757) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3757) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 45 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3757 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1383) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1384) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1385) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1384) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1384 {s : ℕ} (hs : 3757 ≤ s) :
    epeakE s 1384 < (1 + (8 / 3) * (2 / 3) ^ 1384) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1384

theorem dc_neg_of_ge_m1384 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1384)) / 16 + G / (64 * 3 ^ 1384))
        + epeakE s 1384)
    (hs : 3757 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1384

theorem threshold_m1385 : epeakE 3760 1385 < (1 + (8 / 3) * (2 / 3) ^ 1385) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3760) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3760) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 48 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3760 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1384) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1385) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1386) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1385) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1385 {s : ℕ} (hs : 3760 ≤ s) :
    epeakE s 1385 < (1 + (8 / 3) * (2 / 3) ^ 1385) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1385

theorem dc_neg_of_ge_m1385 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1385)) / 16 + G / (64 * 3 ^ 1385))
        + epeakE s 1385)
    (hs : 3760 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1385

theorem threshold_m1386 : epeakE 3762 1386 < (1 + (8 / 3) * (2 / 3) ^ 1386) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3762) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3762) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3762 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1385) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1386) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1387) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1386) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1386 {s : ℕ} (hs : 3762 ≤ s) :
    epeakE s 1386 < (1 + (8 / 3) * (2 / 3) ^ 1386) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1386

theorem dc_neg_of_ge_m1386 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1386)) / 16 + G / (64 * 3 ^ 1386))
        + epeakE s 1386)
    (hs : 3762 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1386

theorem threshold_m1387 : epeakE 3765 1387 < (1 + (8 / 3) * (2 / 3) ^ 1387) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3765) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3765) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3765 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1386) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1387) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1388) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1387) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1387 {s : ℕ} (hs : 3765 ≤ s) :
    epeakE s 1387 < (1 + (8 / 3) * (2 / 3) ^ 1387) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1387

theorem dc_neg_of_ge_m1387 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1387)) / 16 + G / (64 * 3 ^ 1387))
        + epeakE s 1387)
    (hs : 3765 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1387

theorem threshold_m1388 : epeakE 3768 1388 < (1 + (8 / 3) * (2 / 3) ^ 1388) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3768) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3768) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 56 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3768 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1387) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1388) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1389) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1388) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1388 {s : ℕ} (hs : 3768 ≤ s) :
    epeakE s 1388 < (1 + (8 / 3) * (2 / 3) ^ 1388) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1388

theorem dc_neg_of_ge_m1388 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1388)) / 16 + G / (64 * 3 ^ 1388))
        + epeakE s 1388)
    (hs : 3768 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1388

theorem threshold_m1389 : epeakE 3770 1389 < (1 + (8 / 3) * (2 / 3) ^ 1389) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3770) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3770) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3770 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1388) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1389) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1390) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1389) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1389 {s : ℕ} (hs : 3770 ≤ s) :
    epeakE s 1389 < (1 + (8 / 3) * (2 / 3) ^ 1389) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1389

theorem dc_neg_of_ge_m1389 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1389)) / 16 + G / (64 * 3 ^ 1389))
        + epeakE s 1389)
    (hs : 3770 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1389

theorem threshold_m1390 : epeakE 3773 1390 < (1 + (8 / 3) * (2 / 3) ^ 1390) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3773) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3773) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3773 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1389) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1390) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1391) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1390) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1390 {s : ℕ} (hs : 3773 ≤ s) :
    epeakE s 1390 < (1 + (8 / 3) * (2 / 3) ^ 1390) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1390

theorem dc_neg_of_ge_m1390 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1390)) / 16 + G / (64 * 3 ^ 1390))
        + epeakE s 1390)
    (hs : 3773 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1390

theorem threshold_m1391 : epeakE 3776 1391 < (1 + (8 / 3) * (2 / 3) ^ 1391) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 3776) = ((108 / 125 : ℝ) ^ 128) ^ 29 * (108 / 125 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 3776) = ((2 / 3 : ℝ) ^ 128) ^ 29 * (2 / 3 : ℝ) ^ 64 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (3776 + 2)) = ((2 : ℝ) ^ 128) ^ 29 * (2 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1390) = ((2 : ℝ) ^ 128) ^ 10 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1391) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1392) = ((3 : ℝ) ^ 128) ^ 10 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1391) = ((2 / 3 : ℝ) ^ 128) ^ 10 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1391 {s : ℕ} (hs : 3776 ≤ s) :
    epeakE s 1391 < (1 + (8 / 3) * (2 / 3) ^ 1391) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1391

theorem dc_neg_of_ge_m1391 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1391)) / 16 + G / (64 * 3 ^ 1391))
        + epeakE s 1391)
    (hs : 3776 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1391

end CollatzConjecture.EPeakDcThresholdsExt173
