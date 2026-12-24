import Collatz.Community.Ledger.EPeakDcThresholdsExt250

/- [lean-e] dc sign thresholds m=2064..2071 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. Importing landed EPeakDcThresholdsExt250; proof uses only epeakE + Ext2 lemmas.
B-B0/P bounds and fac/dc identification NOT established. Collatz not proved. -/

set_option maxRecDepth 100000

namespace CollatzConjecture.EPeakDcThresholdsExt258

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m2064 : epeakE 5599 2064 < (1 + (8 / 3) * (2 / 3) ^ 2064) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5599) = ((108 / 125 : ℝ) ^ 128) ^ 43 * (108 / 125 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5599) = ((2 / 3 : ℝ) ^ 128) ^ 43 * (2 / 3 : ℝ) ^ 95 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5599 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 97 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2063) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 15 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2064) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2065) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2064) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2064 {s : ℕ} (hs : 5599 ≤ s) :
    epeakE s 2064 < (1 + (8 / 3) * (2 / 3) ^ 2064) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2064

theorem dc_neg_of_ge_m2064 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2064)) / 16 + G / (64 * 3 ^ 2064))
        + epeakE s 2064)
    (hs : 5599 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2064

theorem threshold_m2065 : epeakE 5602 2065 < (1 + (8 / 3) * (2 / 3) ^ 2065) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5602) = ((108 / 125 : ℝ) ^ 128) ^ 43 * (108 / 125 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5602) = ((2 / 3 : ℝ) ^ 128) ^ 43 * (2 / 3 : ℝ) ^ 98 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5602 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 100 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2064) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 16 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2065) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2066) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2065) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2065 {s : ℕ} (hs : 5602 ≤ s) :
    epeakE s 2065 < (1 + (8 / 3) * (2 / 3) ^ 2065) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2065

theorem dc_neg_of_ge_m2065 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2065)) / 16 + G / (64 * 3 ^ 2065))
        + epeakE s 2065)
    (hs : 5602 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2065

theorem threshold_m2066 : epeakE 5605 2066 < (1 + (8 / 3) * (2 / 3) ^ 2066) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5605) = ((108 / 125 : ℝ) ^ 128) ^ 43 * (108 / 125 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5605) = ((2 / 3 : ℝ) ^ 128) ^ 43 * (2 / 3 : ℝ) ^ 101 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5605 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2065) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 17 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2066) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2067) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2066) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2066 {s : ℕ} (hs : 5605 ≤ s) :
    epeakE s 2066 < (1 + (8 / 3) * (2 / 3) ^ 2066) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2066

theorem dc_neg_of_ge_m2066 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2066)) / 16 + G / (64 * 3 ^ 2066))
        + epeakE s 2066)
    (hs : 5605 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2066

theorem threshold_m2067 : epeakE 5607 2067 < (1 + (8 / 3) * (2 / 3) ^ 2067) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5607) = ((108 / 125 : ℝ) ^ 128) ^ 43 * (108 / 125 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5607) = ((2 / 3 : ℝ) ^ 128) ^ 43 * (2 / 3 : ℝ) ^ 103 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5607 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 105 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2066) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 18 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2067) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2068) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2067) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2067 {s : ℕ} (hs : 5607 ≤ s) :
    epeakE s 2067 < (1 + (8 / 3) * (2 / 3) ^ 2067) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2067

theorem dc_neg_of_ge_m2067 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2067)) / 16 + G / (64 * 3 ^ 2067))
        + epeakE s 2067)
    (hs : 5607 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2067

theorem threshold_m2068 : epeakE 5610 2068 < (1 + (8 / 3) * (2 / 3) ^ 2068) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5610) = ((108 / 125 : ℝ) ^ 128) ^ 43 * (108 / 125 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5610) = ((2 / 3 : ℝ) ^ 128) ^ 43 * (2 / 3 : ℝ) ^ 106 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5610 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 108 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2067) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 19 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2068) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2069) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2068) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2068 {s : ℕ} (hs : 5610 ≤ s) :
    epeakE s 2068 < (1 + (8 / 3) * (2 / 3) ^ 2068) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2068

theorem dc_neg_of_ge_m2068 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2068)) / 16 + G / (64 * 3 ^ 2068))
        + epeakE s 2068)
    (hs : 5610 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2068

theorem threshold_m2069 : epeakE 5613 2069 < (1 + (8 / 3) * (2 / 3) ^ 2069) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5613) = ((108 / 125 : ℝ) ^ 128) ^ 43 * (108 / 125 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5613) = ((2 / 3 : ℝ) ^ 128) ^ 43 * (2 / 3 : ℝ) ^ 109 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5613 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 111 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2068) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 20 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2069) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2070) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2069) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2069 {s : ℕ} (hs : 5613 ≤ s) :
    epeakE s 2069 < (1 + (8 / 3) * (2 / 3) ^ 2069) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2069

theorem dc_neg_of_ge_m2069 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2069)) / 16 + G / (64 * 3 ^ 2069))
        + epeakE s 2069)
    (hs : 5613 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2069

theorem threshold_m2070 : epeakE 5616 2070 < (1 + (8 / 3) * (2 / 3) ^ 2070) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5616) = ((108 / 125 : ℝ) ^ 128) ^ 43 * (108 / 125 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5616) = ((2 / 3 : ℝ) ^ 128) ^ 43 * (2 / 3 : ℝ) ^ 112 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5616 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2069) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 21 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2070) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2071) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2070) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2070 {s : ℕ} (hs : 5616 ≤ s) :
    epeakE s 2070 < (1 + (8 / 3) * (2 / 3) ^ 2070) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2070

theorem dc_neg_of_ge_m2070 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2070)) / 16 + G / (64 * 3 ^ 2070))
        + epeakE s 2070)
    (hs : 5616 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2070

theorem threshold_m2071 : epeakE 5618 2071 < (1 + (8 / 3) * (2 / 3) ^ 2071) / 16 := by
  rw [epeakE,
    show ((108 / 125 : ℝ) ^ 5618) = ((108 / 125 : ℝ) ^ 128) ^ 43 * (108 / 125 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 5618) = ((2 / 3 : ℝ) ^ 128) ^ 43 * (2 / 3 : ℝ) ^ 114 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ (5618 + 2)) = ((2 : ℝ) ^ 128) ^ 43 * (2 : ℝ) ^ 116 by rw [← pow_mul, ← pow_add],
    show ((2 : ℝ) ^ 2070) = ((2 : ℝ) ^ 128) ^ 16 * (2 : ℝ) ^ 22 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2071) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add],
    show ((3 : ℝ) ^ 2072) = ((3 : ℝ) ^ 128) ^ 16 * (3 : ℝ) ^ 24 by rw [← pow_mul, ← pow_add],
    show ((2 / 3 : ℝ) ^ 2071) = ((2 / 3 : ℝ) ^ 128) ^ 16 * (2 / 3 : ℝ) ^ 23 by rw [← pow_mul, ← pow_add]]
  norm_num

theorem epeakE_lt_of_ge_m2071 {s : ℕ} (hs : 5618 ≤ s) :
    epeakE s 2071 < (1 + (8 / 3) * (2 / 3) ^ 2071) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m2071

theorem dc_neg_of_ge_m2071 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 2071)) / 16 + G / (64 * 3 ^ 2071))
        + epeakE s 2071)
    (hs : 5618 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m2071

end CollatzConjecture.EPeakDcThresholdsExt258
