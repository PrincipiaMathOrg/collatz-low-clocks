import Collatz.Community.Ledger.EPeakDcThresholdsExt8

/- [lean-e] dc sign thresholds m=72..79 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt9

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m72 : epeakE 202 72 < (1 + (8 / 3) * (2 / 3) ^ 72) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m72 {s : ℕ} (hs : 202 ≤ s) :
    epeakE s 72 < (1 + (8 / 3) * (2 / 3) ^ 72) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m72

theorem dc_neg_of_ge_m72 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 72)) / 16 + G / (64 * 3 ^ 72))
        + epeakE s 72)
    (hs : 202 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m72

theorem threshold_m73 : epeakE 205 73 < (1 + (8 / 3) * (2 / 3) ^ 73) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m73 {s : ℕ} (hs : 205 ≤ s) :
    epeakE s 73 < (1 + (8 / 3) * (2 / 3) ^ 73) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m73

theorem dc_neg_of_ge_m73 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 73)) / 16 + G / (64 * 3 ^ 73))
        + epeakE s 73)
    (hs : 205 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m73

theorem threshold_m74 : epeakE 207 74 < (1 + (8 / 3) * (2 / 3) ^ 74) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m74 {s : ℕ} (hs : 207 ≤ s) :
    epeakE s 74 < (1 + (8 / 3) * (2 / 3) ^ 74) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m74

theorem dc_neg_of_ge_m74 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 74)) / 16 + G / (64 * 3 ^ 74))
        + epeakE s 74)
    (hs : 207 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m74

theorem threshold_m75 : epeakE 210 75 < (1 + (8 / 3) * (2 / 3) ^ 75) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m75 {s : ℕ} (hs : 210 ≤ s) :
    epeakE s 75 < (1 + (8 / 3) * (2 / 3) ^ 75) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m75

theorem dc_neg_of_ge_m75 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 75)) / 16 + G / (64 * 3 ^ 75))
        + epeakE s 75)
    (hs : 210 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m75

theorem threshold_m76 : epeakE 213 76 < (1 + (8 / 3) * (2 / 3) ^ 76) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m76 {s : ℕ} (hs : 213 ≤ s) :
    epeakE s 76 < (1 + (8 / 3) * (2 / 3) ^ 76) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m76

theorem dc_neg_of_ge_m76 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 76)) / 16 + G / (64 * 3 ^ 76))
        + epeakE s 76)
    (hs : 213 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m76

theorem threshold_m77 : epeakE 216 77 < (1 + (8 / 3) * (2 / 3) ^ 77) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m77 {s : ℕ} (hs : 216 ≤ s) :
    epeakE s 77 < (1 + (8 / 3) * (2 / 3) ^ 77) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m77

theorem dc_neg_of_ge_m77 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 77)) / 16 + G / (64 * 3 ^ 77))
        + epeakE s 77)
    (hs : 216 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m77

theorem threshold_m78 : epeakE 218 78 < (1 + (8 / 3) * (2 / 3) ^ 78) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m78 {s : ℕ} (hs : 218 ≤ s) :
    epeakE s 78 < (1 + (8 / 3) * (2 / 3) ^ 78) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m78

theorem dc_neg_of_ge_m78 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 78)) / 16 + G / (64 * 3 ^ 78))
        + epeakE s 78)
    (hs : 218 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m78

theorem threshold_m79 : epeakE 221 79 < (1 + (8 / 3) * (2 / 3) ^ 79) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m79 {s : ℕ} (hs : 221 ≤ s) :
    epeakE s 79 < (1 + (8 / 3) * (2 / 3) ^ 79) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m79

theorem dc_neg_of_ge_m79 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 79)) / 16 + G / (64 * 3 ^ 79))
        + epeakE s 79)
    (hs : 221 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m79

end CollatzConjecture.EPeakDcThresholdsExt9
