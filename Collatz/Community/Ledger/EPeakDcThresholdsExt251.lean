import Collatz.Community.Ledger.EPeakDcThresholdsExt244

/- [lean-e] dc sign thresholds m=2008..2015 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers.
Ext245-250 held unlanded at claim time, imports landed Ext244 instead (precedent; proof uses only epeakE + Ext2 lemmas, statements unchanged).
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt251

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2008 : epeakE 5448 2008 < (1 + (8 / 3) * (2 / 3) ^ 2008) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5448) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5448) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 72 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5448 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2007) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2008) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2009) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2008) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2008 {s : ℕ} (hs : 5448 ≤ s) :
    epeakE s 2008 < (1 + (8 / 3) * (2 / 3) ^ 2008) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2008

theorem dc_neg_of_ge_m2008 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2008)) / 16 + G / (64 * 3 ^ 2008))
        + epeakE s 2008)
    (hs : 5448 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2008

theorem threshold_m2009 : epeakE 5450 2009 < (1 + (8 / 3) * (2 / 3) ^ 2009) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5450) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5450) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 74 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5450 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 76 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2008) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2009) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2010) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2009) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2009 {s : ℕ} (hs : 5450 ≤ s) :
    epeakE s 2009 < (1 + (8 / 3) * (2 / 3) ^ 2009) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2009

theorem dc_neg_of_ge_m2009 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2009)) / 16 + G / (64 * 3 ^ 2009))
        + epeakE s 2009)
    (hs : 5450 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2009

theorem threshold_m2010 : epeakE 5453 2010 < (1 + (8 / 3) * (2 / 3) ^ 2010) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5453) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5453) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 77 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5453 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 79 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2009) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 89 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2010) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2011) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2010) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2010 {s : ℕ} (hs : 5453 ≤ s) :
    epeakE s 2010 < (1 + (8 / 3) * (2 / 3) ^ 2010) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2010

theorem dc_neg_of_ge_m2010 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2010)) / 16 + G / (64 * 3 ^ 2010))
        + epeakE s 2010)
    (hs : 5453 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2010

theorem threshold_m2011 : epeakE 5456 2011 < (1 + (8 / 3) * (2 / 3) ^ 2011) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5456) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5456) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 80 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5456 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2010) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2011) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2012) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2011) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2011 {s : ℕ} (hs : 5456 ≤ s) :
    epeakE s 2011 < (1 + (8 / 3) * (2 / 3) ^ 2011) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2011

theorem dc_neg_of_ge_m2011 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2011)) / 16 + G / (64 * 3 ^ 2011))
        + epeakE s 2011)
    (hs : 5456 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2011

theorem threshold_m2012 : epeakE 5458 2012 < (1 + (8 / 3) * (2 / 3) ^ 2012) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5458) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5458) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 82 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5458 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 84 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2011) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2012) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2013) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2012) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2012 {s : ℕ} (hs : 5458 ≤ s) :
    epeakE s 2012 < (1 + (8 / 3) * (2 / 3) ^ 2012) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2012

theorem dc_neg_of_ge_m2012 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2012)) / 16 + G / (64 * 3 ^ 2012))
        + epeakE s 2012)
    (hs : 5458 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2012

theorem threshold_m2013 : epeakE 5461 2013 < (1 + (8 / 3) * (2 / 3) ^ 2013) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5461) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5461) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 85 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5461 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 87 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2012) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 92 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2013) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2014) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2013) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2013 {s : ℕ} (hs : 5461 ≤ s) :
    epeakE s 2013 < (1 + (8 / 3) * (2 / 3) ^ 2013) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2013

theorem dc_neg_of_ge_m2013 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2013)) / 16 + G / (64 * 3 ^ 2013))
        + epeakE s 2013)
    (hs : 5461 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2013

theorem threshold_m2014 : epeakE 5464 2014 < (1 + (8 / 3) * (2 / 3) ^ 2014) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5464) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5464) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 88 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5464 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 90 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2013) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2014) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2015) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2014) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2014 {s : ℕ} (hs : 5464 ≤ s) :
    epeakE s 2014 < (1 + (8 / 3) * (2 / 3) ^ 2014) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2014

theorem dc_neg_of_ge_m2014 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2014)) / 16 + G / (64 * 3 ^ 2014))
        + epeakE s 2014)
    (hs : 5464 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2014

theorem threshold_m2015 : epeakE 5467 2015 < (1 + (8 / 3) * (2 / 3) ^ 2015) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5467) = ((108 / 125 : ℝ) ^ 128) ^ 42 * (108 / 125 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5467) = ((2 / 3 : ℝ) ^ 128) ^ 42 * (2 / 3 : ℝ) ^ 91 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5467 + 2)) = ((2 : ℝ) ^ 128) ^ 42 * (2 : ℝ) ^ 93 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2014) = ((2 : ℝ) ^ 128) ^ 15 * (2 : ℝ) ^ 94 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2015) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2016) = ((3 : ℝ) ^ 128) ^ 15 * (3 : ℝ) ^ 96 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2015) = ((2 / 3 : ℝ) ^ 128) ^ 15 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2015 {s : ℕ} (hs : 5467 ≤ s) :
    epeakE s 2015 < (1 + (8 / 3) * (2 / 3) ^ 2015) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2015

theorem dc_neg_of_ge_m2015 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2015)) / 16 + G / (64 * 3 ^ 2015))
        + epeakE s 2015)
    (hs : 5467 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2015

end CollatzConjecture.EPeakDcThresholdsExt251
