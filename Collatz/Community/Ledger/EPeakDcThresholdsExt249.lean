import Collatz.Community.Ledger.EPeakDcThresholdsExt234

/- [lean-e] dc sign thresholds m=1992..1999 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt234; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt249

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m1992 : epeakE 5404 1992 < (1 + (8 / 3) * (2 / 3) ^ 1992) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5404) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5404) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 28 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5404 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 30 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1991) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1992) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1993) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1992) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1992 {s : ℕ} (hs : 5404 ≤ s) :
    epeakE s 1992 < (1 + (8 / 3) * (2 / 3) ^ 1992) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1992

theorem dc_neg_of_ge_m1992 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1992)) / 16 + G / (64 * 3 ^ 1992))
        + epeakE s 1992)
    (hs : 5404 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1992

theorem threshold_m1993 : epeakE 5407 1993 < (1 + (8 / 3) * (2 / 3) ^ 1993) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5407) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5407) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 31 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5407 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 33 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1992) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1993) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1994) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1993) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1993 {s : ℕ} (hs : 5407 ≤ s) :
    epeakE s 1993 < (1 + (8 / 3) * (2 / 3) ^ 1993) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1993

theorem dc_neg_of_ge_m1993 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1993)) / 16 + G / (64 * 3 ^ 1993))
        + epeakE s 1993)
    (hs : 5407 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1993

theorem threshold_m1994 : epeakE 5410 1994 < (1 + (8 / 3) * (2 / 3) ^ 1994) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5410) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5410) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 34 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5410 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1993) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 73 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1994) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1995) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1994) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1994 {s : ℕ} (hs : 5410 ≤ s) :
    epeakE s 1994 < (1 + (8 / 3) * (2 / 3) ^ 1994) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1994

theorem dc_neg_of_ge_m1994 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1994)) / 16 + G / (64 * 3 ^ 1994))
        + epeakE s 1994)
    (hs : 5410 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1994

theorem threshold_m1995 : epeakE 5412 1995 < (1 + (8 / 3) * (2 / 3) ^ 1995) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5412) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5412) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 36 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5412 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 38 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1994) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1995) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1996) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1995) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1995 {s : ℕ} (hs : 5412 ≤ s) :
    epeakE s 1995 < (1 + (8 / 3) * (2 / 3) ^ 1995) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1995

theorem dc_neg_of_ge_m1995 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1995)) / 16 + G / (64 * 3 ^ 1995))
        + epeakE s 1995)
    (hs : 5412 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1995

theorem threshold_m1996 : epeakE 5415 1996 < (1 + (8 / 3) * (2 / 3) ^ 1996) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5415) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5415) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 39 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5415 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 41 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1995) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 75 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1996) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1997) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1996) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1996 {s : ℕ} (hs : 5415 ≤ s) :
    epeakE s 1996 < (1 + (8 / 3) * (2 / 3) ^ 1996) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1996

theorem dc_neg_of_ge_m1996 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1996)) / 16 + G / (64 * 3 ^ 1996))
        + epeakE s 1996)
    (hs : 5415 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1996

theorem threshold_m1997 : epeakE 5418 1997 < (1 + (8 / 3) * (2 / 3) ^ 1997) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5418) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5418) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 42 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5418 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1996) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1997) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1998) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1997) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1997 {s : ℕ} (hs : 5418 ≤ s) :
    epeakE s 1997 < (1 + (8 / 3) * (2 / 3) ^ 1997) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1997

theorem dc_neg_of_ge_m1997 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1997)) / 16 + G / (64 * 3 ^ 1997))
        + epeakE s 1997)
    (hs : 5418 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1997

theorem threshold_m1998 : epeakE 5420 1998 < (1 + (8 / 3) * (2 / 3) ^ 1998) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5420) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5420) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 44 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5420 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 46 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1997) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1998) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1999) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1998) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1998 {s : ℕ} (hs : 5420 ≤ s) :
    epeakE s 1998 < (1 + (8 / 3) * (2 / 3) ^ 1998) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1998

theorem dc_neg_of_ge_m1998 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1998)) / 16 + G / (64 * 3 ^ 1998))
        + epeakE s 1998)
    (hs : 5420 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1998

theorem threshold_m1999 : epeakE 5423 1999 < (1 + (8 / 3) * (2 / 3) ^ 1999) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5423) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5423) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 47 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5423 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 49 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1998) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 78 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 1999) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2000) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 1999) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m1999 {s : ℕ} (hs : 5423 ≤ s) :
    epeakE s 1999 < (1 + (8 / 3) * (2 / 3) ^ 1999) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m1999

theorem dc_neg_of_ge_m1999 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 1999)) / 16 + G / (64 * 3 ^ 1999))
        + epeakE s 1999)
    (hs : 5423 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m1999

end CollatzConjecture.EPeakDcThresholdsExt249
