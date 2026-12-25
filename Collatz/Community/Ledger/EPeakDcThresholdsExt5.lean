import Collatz.Community.Ledger.EPeakDcThresholdsExt4

/- [lean-e] dc sign thresholds m=40..47 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt5

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m40 : epeakE 115 40 < (1 + (8 / 3) * (2 / 3) ^ 40) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m40 {s : ℕ} (hs : 115 ≤ s) :
    epeakE s 40 < (1 + (8 / 3) * (2 / 3) ^ 40) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m40

theorem dc_neg_of_ge_m40 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 40)) / 16 + G / (64 * 3 ^ 40))
        + epeakE s 40)
    (hs : 115 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m40

theorem threshold_m41 : epeakE 118 41 < (1 + (8 / 3) * (2 / 3) ^ 41) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m41 {s : ℕ} (hs : 118 ≤ s) :
    epeakE s 41 < (1 + (8 / 3) * (2 / 3) ^ 41) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m41

theorem dc_neg_of_ge_m41 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 41)) / 16 + G / (64 * 3 ^ 41))
        + epeakE s 41)
    (hs : 118 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m41

theorem threshold_m42 : epeakE 121 42 < (1 + (8 / 3) * (2 / 3) ^ 42) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m42 {s : ℕ} (hs : 121 ≤ s) :
    epeakE s 42 < (1 + (8 / 3) * (2 / 3) ^ 42) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m42

theorem dc_neg_of_ge_m42 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 42)) / 16 + G / (64 * 3 ^ 42))
        + epeakE s 42)
    (hs : 121 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m42

theorem threshold_m43 : epeakE 123 43 < (1 + (8 / 3) * (2 / 3) ^ 43) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m43 {s : ℕ} (hs : 123 ≤ s) :
    epeakE s 43 < (1 + (8 / 3) * (2 / 3) ^ 43) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m43

theorem dc_neg_of_ge_m43 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 43)) / 16 + G / (64 * 3 ^ 43))
        + epeakE s 43)
    (hs : 123 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m43

theorem threshold_m44 : epeakE 126 44 < (1 + (8 / 3) * (2 / 3) ^ 44) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m44 {s : ℕ} (hs : 126 ≤ s) :
    epeakE s 44 < (1 + (8 / 3) * (2 / 3) ^ 44) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m44

theorem dc_neg_of_ge_m44 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 44)) / 16 + G / (64 * 3 ^ 44))
        + epeakE s 44)
    (hs : 126 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m44

theorem threshold_m45 : epeakE 129 45 < (1 + (8 / 3) * (2 / 3) ^ 45) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m45 {s : ℕ} (hs : 129 ≤ s) :
    epeakE s 45 < (1 + (8 / 3) * (2 / 3) ^ 45) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m45

theorem dc_neg_of_ge_m45 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 45)) / 16 + G / (64 * 3 ^ 45))
        + epeakE s 45)
    (hs : 129 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m45

theorem threshold_m46 : epeakE 132 46 < (1 + (8 / 3) * (2 / 3) ^ 46) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m46 {s : ℕ} (hs : 132 ≤ s) :
    epeakE s 46 < (1 + (8 / 3) * (2 / 3) ^ 46) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m46

theorem dc_neg_of_ge_m46 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 46)) / 16 + G / (64 * 3 ^ 46))
        + epeakE s 46)
    (hs : 132 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m46

theorem threshold_m47 : epeakE 134 47 < (1 + (8 / 3) * (2 / 3) ^ 47) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m47 {s : ℕ} (hs : 134 ≤ s) :
    epeakE s 47 < (1 + (8 / 3) * (2 / 3) ^ 47) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m47

theorem dc_neg_of_ge_m47 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 47)) / 16 + G / (64 * 3 ^ 47))
        + epeakE s 47)
    (hs : 134 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m47

end CollatzConjecture.EPeakDcThresholdsExt5
