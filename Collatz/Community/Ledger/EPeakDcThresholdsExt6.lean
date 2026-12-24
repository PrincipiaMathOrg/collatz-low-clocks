import Collatz.Community.Ledger.EPeakDcThresholdsExt5

/- [lean-e] dc sign thresholds m=48..55 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt6

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m48 : epeakE 137 48 < (1 + (8 / 3) * (2 / 3) ^ 48) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m48 {s : ℕ} (hs : 137 ≤ s) :
    epeakE s 48 < (1 + (8 / 3) * (2 / 3) ^ 48) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m48

theorem dc_neg_of_ge_m48 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 48)) / 16 + G / (64 * 3 ^ 48))
        + epeakE s 48)
    (hs : 137 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m48

theorem threshold_m49 : epeakE 140 49 < (1 + (8 / 3) * (2 / 3) ^ 49) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m49 {s : ℕ} (hs : 140 ≤ s) :
    epeakE s 49 < (1 + (8 / 3) * (2 / 3) ^ 49) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m49

theorem dc_neg_of_ge_m49 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 49)) / 16 + G / (64 * 3 ^ 49))
        + epeakE s 49)
    (hs : 140 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m49

theorem threshold_m50 : epeakE 142 50 < (1 + (8 / 3) * (2 / 3) ^ 50) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m50 {s : ℕ} (hs : 142 ≤ s) :
    epeakE s 50 < (1 + (8 / 3) * (2 / 3) ^ 50) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m50

theorem dc_neg_of_ge_m50 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 50)) / 16 + G / (64 * 3 ^ 50))
        + epeakE s 50)
    (hs : 142 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m50

theorem threshold_m51 : epeakE 145 51 < (1 + (8 / 3) * (2 / 3) ^ 51) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m51 {s : ℕ} (hs : 145 ≤ s) :
    epeakE s 51 < (1 + (8 / 3) * (2 / 3) ^ 51) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m51

theorem dc_neg_of_ge_m51 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 51)) / 16 + G / (64 * 3 ^ 51))
        + epeakE s 51)
    (hs : 145 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m51

theorem threshold_m52 : epeakE 148 52 < (1 + (8 / 3) * (2 / 3) ^ 52) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m52 {s : ℕ} (hs : 148 ≤ s) :
    epeakE s 52 < (1 + (8 / 3) * (2 / 3) ^ 52) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m52

theorem dc_neg_of_ge_m52 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 52)) / 16 + G / (64 * 3 ^ 52))
        + epeakE s 52)
    (hs : 148 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m52

theorem threshold_m53 : epeakE 150 53 < (1 + (8 / 3) * (2 / 3) ^ 53) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m53 {s : ℕ} (hs : 150 ≤ s) :
    epeakE s 53 < (1 + (8 / 3) * (2 / 3) ^ 53) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m53

theorem dc_neg_of_ge_m53 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 53)) / 16 + G / (64 * 3 ^ 53))
        + epeakE s 53)
    (hs : 150 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m53

theorem threshold_m54 : epeakE 153 54 < (1 + (8 / 3) * (2 / 3) ^ 54) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m54 {s : ℕ} (hs : 153 ≤ s) :
    epeakE s 54 < (1 + (8 / 3) * (2 / 3) ^ 54) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m54

theorem dc_neg_of_ge_m54 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 54)) / 16 + G / (64 * 3 ^ 54))
        + epeakE s 54)
    (hs : 153 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m54

theorem threshold_m55 : epeakE 156 55 < (1 + (8 / 3) * (2 / 3) ^ 55) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m55 {s : ℕ} (hs : 156 ≤ s) :
    epeakE s 55 < (1 + (8 / 3) * (2 / 3) ^ 55) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m55

theorem dc_neg_of_ge_m55 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 55)) / 16 + G / (64 * 3 ^ 55))
        + epeakE s 55)
    (hs : 156 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m55

end CollatzConjecture.EPeakDcThresholdsExt6
