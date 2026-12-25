import Collatz.Community.Ledger.EPeakDcThresholdsExt242

/- [lean-e] dc sign thresholds m=2000..2007 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt242; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt250

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2000 : epeakE 5426 2000 < (1 + (8 / 3) * (2 / 3) ^ 2000) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5426) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5426) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 50 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5426 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 52 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 1999) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2000) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2001) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2000) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2000 {s : ℕ} (hs : 5426 ≤ s) :
    epeakE s 2000 < (1 + (8 / 3) * (2 / 3) ^ 2000) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2000

theorem dc_neg_of_ge_m2000 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2000)) / 16 + G / (64 * 3 ^ 2000))
        + epeakE s 2000)
    (hs : 5426 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2000

theorem threshold_m2001 : epeakE 5429 2001 < (1 + (8 / 3) * (2 / 3) ^ 2001) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5429) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5429) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 53 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5429 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2000) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2001) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2002) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2001) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2001 {s : ℕ} (hs : 5429 ≤ s) :
    epeakE s 2001 < (1 + (8 / 3) * (2 / 3) ^ 2001) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2001

theorem dc_neg_of_ge_m2001 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2001)) / 16 + G / (64 * 3 ^ 2001))
        + epeakE s 2001)
    (hs : 5429 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2001

theorem threshold_m2002 : epeakE 5431 2002 < (1 + (8 / 3) * (2 / 3) ^ 2002) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5431) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5431) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 55 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5431 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 57 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2001) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 81 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2002) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2003) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2002) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2002 {s : ℕ} (hs : 5431 ≤ s) :
    epeakE s 2002 < (1 + (8 / 3) * (2 / 3) ^ 2002) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2002

theorem dc_neg_of_ge_m2002 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2002)) / 16 + G / (64 * 3 ^ 2002))
        + epeakE s 2002)
    (hs : 5431 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2002

theorem threshold_m2003 : epeakE 5434 2003 < (1 + (8 / 3) * (2 / 3) ^ 2003) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5434) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5434) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 58 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5434 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 60 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2002) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2003) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2004) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2003) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2003 {s : ℕ} (hs : 5434 ≤ s) :
    epeakE s 2003 < (1 + (8 / 3) * (2 / 3) ^ 2003) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2003

theorem dc_neg_of_ge_m2003 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2003)) / 16 + G / (64 * 3 ^ 2003))
        + epeakE s 2003)
    (hs : 5434 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2003

theorem threshold_m2004 : epeakE 5437 2004 < (1 + (8 / 3) * (2 / 3) ^ 2004) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5437) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5437) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 61 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5437 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2003) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 83 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2004) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2005) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2004) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2004 {s : ℕ} (hs : 5437 ≤ s) :
    epeakE s 2004 < (1 + (8 / 3) * (2 / 3) ^ 2004) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2004

theorem dc_neg_of_ge_m2004 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2004)) / 16 + G / (64 * 3 ^ 2004))
        + epeakE s 2004)
    (hs : 5437 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2004

theorem threshold_m2005 : epeakE 5439 2005 < (1 + (8 / 3) * (2 / 3) ^ 2005) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5439) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5439) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 63 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5439 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 65 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2004) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2005) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2006) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2005) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2005 {s : ℕ} (hs : 5439 ≤ s) :
    epeakE s 2005 < (1 + (8 / 3) * (2 / 3) ^ 2005) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2005

theorem dc_neg_of_ge_m2005 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2005)) / 16 + G / (64 * 3 ^ 2005))
        + epeakE s 2005)
    (hs : 5439 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2005

theorem threshold_m2006 : epeakE 5442 2006 < (1 + (8 / 3) * (2 / 3) ^ 2006) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5442) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5442) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 66 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5442 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 68 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2005) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2006) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2007) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2006) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2006 {s : ℕ} (hs : 5442 ≤ s) :
    epeakE s 2006 < (1 + (8 / 3) * (2 / 3) ^ 2006) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2006

theorem dc_neg_of_ge_m2006 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2006)) / 16 + G / (64 * 3 ^ 2006))
        + epeakE s 2006)
    (hs : 5442 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2006

theorem threshold_m2007 : epeakE 5445 2007 < (1 + (8 / 3) * (2 / 3) ^ 2007) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5445) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5445) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 69 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5445 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 71 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2006) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 86 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2007) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2008) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2007) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2007 {s : ℕ} (hs : 5445 ≤ s) :
    epeakE s 2007 < (1 + (8 / 3) * (2 / 3) ^ 2007) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2007

theorem dc_neg_of_ge_m2007 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2007)) / 16 + G / (64 * 3 ^ 2007))
        + epeakE s 2007)
    (hs : 5445 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2007

end CollatzConjecture.EPeakDcThresholdsExt250
