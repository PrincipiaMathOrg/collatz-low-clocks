import Collatz.Community.Ledger.EPeakDcThresholdsExt9

/- [lean-e] dc sign thresholds m=80..87 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt10

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m80 : epeakE 224 80 < (1 + (8 / 3) * (2 / 3) ^ 80) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m80 {s : ℕ} (hs : 224 ≤ s) :
    epeakE s 80 < (1 + (8 / 3) * (2 / 3) ^ 80) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m80

theorem dc_neg_of_ge_m80 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 80)) / 16 + G / (64 * 3 ^ 80))
        + epeakE s 80)
    (hs : 224 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m80

theorem threshold_m81 : epeakE 226 81 < (1 + (8 / 3) * (2 / 3) ^ 81) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m81 {s : ℕ} (hs : 226 ≤ s) :
    epeakE s 81 < (1 + (8 / 3) * (2 / 3) ^ 81) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m81

theorem dc_neg_of_ge_m81 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 81)) / 16 + G / (64 * 3 ^ 81))
        + epeakE s 81)
    (hs : 226 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m81

theorem threshold_m82 : epeakE 229 82 < (1 + (8 / 3) * (2 / 3) ^ 82) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m82 {s : ℕ} (hs : 229 ≤ s) :
    epeakE s 82 < (1 + (8 / 3) * (2 / 3) ^ 82) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m82

theorem dc_neg_of_ge_m82 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 82)) / 16 + G / (64 * 3 ^ 82))
        + epeakE s 82)
    (hs : 229 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m82

theorem threshold_m83 : epeakE 232 83 < (1 + (8 / 3) * (2 / 3) ^ 83) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m83 {s : ℕ} (hs : 232 ≤ s) :
    epeakE s 83 < (1 + (8 / 3) * (2 / 3) ^ 83) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m83

theorem dc_neg_of_ge_m83 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 83)) / 16 + G / (64 * 3 ^ 83))
        + epeakE s 83)
    (hs : 232 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m83

theorem threshold_m84 : epeakE 234 84 < (1 + (8 / 3) * (2 / 3) ^ 84) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m84 {s : ℕ} (hs : 234 ≤ s) :
    epeakE s 84 < (1 + (8 / 3) * (2 / 3) ^ 84) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m84

theorem dc_neg_of_ge_m84 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 84)) / 16 + G / (64 * 3 ^ 84))
        + epeakE s 84)
    (hs : 234 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m84

theorem threshold_m85 : epeakE 237 85 < (1 + (8 / 3) * (2 / 3) ^ 85) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m85 {s : ℕ} (hs : 237 ≤ s) :
    epeakE s 85 < (1 + (8 / 3) * (2 / 3) ^ 85) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m85

theorem dc_neg_of_ge_m85 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 85)) / 16 + G / (64 * 3 ^ 85))
        + epeakE s 85)
    (hs : 237 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m85

theorem threshold_m86 : epeakE 240 86 < (1 + (8 / 3) * (2 / 3) ^ 86) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m86 {s : ℕ} (hs : 240 ≤ s) :
    epeakE s 86 < (1 + (8 / 3) * (2 / 3) ^ 86) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m86

theorem dc_neg_of_ge_m86 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 86)) / 16 + G / (64 * 3 ^ 86))
        + epeakE s 86)
    (hs : 240 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m86

theorem threshold_m87 : epeakE 243 87 < (1 + (8 / 3) * (2 / 3) ^ 87) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m87 {s : ℕ} (hs : 243 ≤ s) :
    epeakE s 87 < (1 + (8 / 3) * (2 / 3) ^ 87) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m87

theorem dc_neg_of_ge_m87 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 87)) / 16 + G / (64 * 3 ^ 87))
        + epeakE s 87)
    (hs : 243 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m87

end CollatzConjecture.EPeakDcThresholdsExt10
