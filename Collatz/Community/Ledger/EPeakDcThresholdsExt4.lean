import Collatz.Community.Ledger.EPeakDcThresholdsExt3

/- [lean-e] dc sign thresholds m=32..39 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt4

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m32 : epeakE 94 32 < (1 + (8 / 3) * (2 / 3) ^ 32) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m32 {s : ℕ} (hs : 94 ≤ s) :
    epeakE s 32 < (1 + (8 / 3) * (2 / 3) ^ 32) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m32

theorem dc_neg_of_ge_m32 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 32)) / 16 + G / (64 * 3 ^ 32))
        + epeakE s 32)
    (hs : 94 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m32

theorem threshold_m33 : epeakE 96 33 < (1 + (8 / 3) * (2 / 3) ^ 33) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m33 {s : ℕ} (hs : 96 ≤ s) :
    epeakE s 33 < (1 + (8 / 3) * (2 / 3) ^ 33) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m33

theorem dc_neg_of_ge_m33 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 33)) / 16 + G / (64 * 3 ^ 33))
        + epeakE s 33)
    (hs : 96 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m33

theorem threshold_m34 : epeakE 99 34 < (1 + (8 / 3) * (2 / 3) ^ 34) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m34 {s : ℕ} (hs : 99 ≤ s) :
    epeakE s 34 < (1 + (8 / 3) * (2 / 3) ^ 34) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m34

theorem dc_neg_of_ge_m34 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 34)) / 16 + G / (64 * 3 ^ 34))
        + epeakE s 34)
    (hs : 99 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m34

theorem threshold_m35 : epeakE 102 35 < (1 + (8 / 3) * (2 / 3) ^ 35) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m35 {s : ℕ} (hs : 102 ≤ s) :
    epeakE s 35 < (1 + (8 / 3) * (2 / 3) ^ 35) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m35

theorem dc_neg_of_ge_m35 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 35)) / 16 + G / (64 * 3 ^ 35))
        + epeakE s 35)
    (hs : 102 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m35

theorem threshold_m36 : epeakE 104 36 < (1 + (8 / 3) * (2 / 3) ^ 36) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m36 {s : ℕ} (hs : 104 ≤ s) :
    epeakE s 36 < (1 + (8 / 3) * (2 / 3) ^ 36) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m36

theorem dc_neg_of_ge_m36 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 36)) / 16 + G / (64 * 3 ^ 36))
        + epeakE s 36)
    (hs : 104 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m36

theorem threshold_m37 : epeakE 107 37 < (1 + (8 / 3) * (2 / 3) ^ 37) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m37 {s : ℕ} (hs : 107 ≤ s) :
    epeakE s 37 < (1 + (8 / 3) * (2 / 3) ^ 37) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m37

theorem dc_neg_of_ge_m37 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 37)) / 16 + G / (64 * 3 ^ 37))
        + epeakE s 37)
    (hs : 107 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m37

theorem threshold_m38 : epeakE 110 38 < (1 + (8 / 3) * (2 / 3) ^ 38) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m38 {s : ℕ} (hs : 110 ≤ s) :
    epeakE s 38 < (1 + (8 / 3) * (2 / 3) ^ 38) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m38

theorem dc_neg_of_ge_m38 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 38)) / 16 + G / (64 * 3 ^ 38))
        + epeakE s 38)
    (hs : 110 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m38

theorem threshold_m39 : epeakE 113 39 < (1 + (8 / 3) * (2 / 3) ^ 39) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m39 {s : ℕ} (hs : 113 ≤ s) :
    epeakE s 39 < (1 + (8 / 3) * (2 / 3) ^ 39) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m39

theorem dc_neg_of_ge_m39 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 39)) / 16 + G / (64 * 3 ^ 39))
        + epeakE s 39)
    (hs : 113 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m39

end CollatzConjecture.EPeakDcThresholdsExt4
