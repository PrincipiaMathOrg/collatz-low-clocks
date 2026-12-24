import Collatz.Community.Ledger.EPeakDcThresholdsExt44

/- [lean-e] dc sign thresholds m=360..367 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Imports landed Ext44; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt45

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m360 : epeakE 982 360 < (1 + (8 / 3) * (2 / 3) ^ 360) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 982) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 982) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (982 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 359) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 360) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 361) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 360) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m360 {s : ℕ} (hs : 982 ≤ s) :
    epeakE s 360 < (1 + (8 / 3) * (2 / 3) ^ 360) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m360

theorem dc_neg_of_ge_m360 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 360)) / 16 + G / (64 * 3 ^ 360))
        + epeakE s 360)
    (hs : 982 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m360

theorem threshold_m361 : epeakE 985 361 < (1 + (8 / 3) * (2 / 3) ^ 361) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 985) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 985) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (985 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 360) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 104 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 361) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 362) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 361) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m361 {s : ℕ} (hs : 985 ≤ s) :
    epeakE s 361 < (1 + (8 / 3) * (2 / 3) ^ 361) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m361

theorem dc_neg_of_ge_m361 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 361)) / 16 + G / (64 * 3 ^ 361))
        + epeakE s 361)
    (hs : 985 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m361

theorem threshold_m362 : epeakE 988 362 < (1 + (8 / 3) * (2 / 3) ^ 362) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 988) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 988) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (988 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 361) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 362) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 363) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 362) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m362 {s : ℕ} (hs : 988 ≤ s) :
    epeakE s 362 < (1 + (8 / 3) * (2 / 3) ^ 362) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m362

theorem dc_neg_of_ge_m362 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 362)) / 16 + G / (64 * 3 ^ 362))
        + epeakE s 362)
    (hs : 988 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m362

theorem threshold_m363 : epeakE 990 363 < (1 + (8 / 3) * (2 / 3) ^ 363) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 990) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 990) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (990 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 362) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 363) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 364) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 363) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m363 {s : ℕ} (hs : 990 ≤ s) :
    epeakE s 363 < (1 + (8 / 3) * (2 / 3) ^ 363) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m363

theorem dc_neg_of_ge_m363 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 363)) / 16 + G / (64 * 3 ^ 363))
        + epeakE s 363)
    (hs : 990 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m363

theorem threshold_m364 : epeakE 993 364 < (1 + (8 / 3) * (2 / 3) ^ 364) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 993) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 993) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (993 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 99 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 363) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 364) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 365) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 364) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m364 {s : ℕ} (hs : 993 ≤ s) :
    epeakE s 364 < (1 + (8 / 3) * (2 / 3) ^ 364) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m364

theorem dc_neg_of_ge_m364 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 364)) / 16 + G / (64 * 3 ^ 364))
        + epeakE s 364)
    (hs : 993 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m364

theorem threshold_m365 : epeakE 996 365 < (1 + (8 / 3) * (2 / 3) ^ 365) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 996) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 996) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (996 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 102 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 364) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 365) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 366) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 365) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m365 {s : ℕ} (hs : 996 ≤ s) :
    epeakE s 365 < (1 + (8 / 3) * (2 / 3) ^ 365) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m365

theorem dc_neg_of_ge_m365 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 365)) / 16 + G / (64 * 3 ^ 365))
        + epeakE s 365)
    (hs : 996 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m365

theorem threshold_m366 : epeakE 999 366 < (1 + (8 / 3) * (2 / 3) ^ 366) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 999) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 999) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (999 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 365) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 366) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 367) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 366) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m366 {s : ℕ} (hs : 999 ≤ s) :
    epeakE s 366 < (1 + (8 / 3) * (2 / 3) ^ 366) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m366

theorem dc_neg_of_ge_m366 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 366)) / 16 + G / (64 * 3 ^ 366))
        + epeakE s 366)
    (hs : 999 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m366

theorem threshold_m367 : epeakE 1001 367 < (1 + (8 / 3) * (2 / 3) ^ 367) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 1001) = ((108 / 125 : ℝ) ^ 128) ^ 7 * (108 / 125 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1001) = ((2 / 3 : ℝ) ^ 128) ^ 7 * (2 / 3 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (1001 + 2)) = ((2 : ℝ) ^ 128) ^ 7 * (2 : ℝ) ^ 107 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 366) = ((2 : ℝ) ^ 128) ^ 2 * (2 : ℝ) ^ 110 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 367) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 368) = ((3 : ℝ) ^ 128) ^ 2 * (3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 367) = ((2 / 3 : ℝ) ^ 128) ^ 2 * (2 / 3 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m367 {s : ℕ} (hs : 1001 ≤ s) :
    epeakE s 367 < (1 + (8 / 3) * (2 / 3) ^ 367) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m367

theorem dc_neg_of_ge_m367 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 367)) / 16 + G / (64 * 3 ^ 367))
        + epeakE s 367)
    (hs : 1001 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m367

end CollatzConjecture.EPeakDcThresholdsExt45
