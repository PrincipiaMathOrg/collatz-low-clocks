import Collatz.Community.Ledger.EPeakDcThresholdsExt7

/- [lean-e] dc sign thresholds m=64..71 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt8

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m64 : epeakE 180 64 < (1 + (8 / 3) * (2 / 3) ^ 64) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m64 {s : ℕ} (hs : 180 ≤ s) :
    epeakE s 64 < (1 + (8 / 3) * (2 / 3) ^ 64) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m64

theorem dc_neg_of_ge_m64 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 64)) / 16 + G / (64 * 3 ^ 64))
        + epeakE s 64)
    (hs : 180 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m64

theorem threshold_m65 : epeakE 183 65 < (1 + (8 / 3) * (2 / 3) ^ 65) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m65 {s : ℕ} (hs : 183 ≤ s) :
    epeakE s 65 < (1 + (8 / 3) * (2 / 3) ^ 65) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m65

theorem dc_neg_of_ge_m65 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 65)) / 16 + G / (64 * 3 ^ 65))
        + epeakE s 65)
    (hs : 183 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m65

theorem threshold_m66 : epeakE 186 66 < (1 + (8 / 3) * (2 / 3) ^ 66) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m66 {s : ℕ} (hs : 186 ≤ s) :
    epeakE s 66 < (1 + (8 / 3) * (2 / 3) ^ 66) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m66

theorem dc_neg_of_ge_m66 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 66)) / 16 + G / (64 * 3 ^ 66))
        + epeakE s 66)
    (hs : 186 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m66

theorem threshold_m67 : epeakE 188 67 < (1 + (8 / 3) * (2 / 3) ^ 67) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m67 {s : ℕ} (hs : 188 ≤ s) :
    epeakE s 67 < (1 + (8 / 3) * (2 / 3) ^ 67) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m67

theorem dc_neg_of_ge_m67 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 67)) / 16 + G / (64 * 3 ^ 67))
        + epeakE s 67)
    (hs : 188 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m67

theorem threshold_m68 : epeakE 191 68 < (1 + (8 / 3) * (2 / 3) ^ 68) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m68 {s : ℕ} (hs : 191 ≤ s) :
    epeakE s 68 < (1 + (8 / 3) * (2 / 3) ^ 68) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m68

theorem dc_neg_of_ge_m68 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 68)) / 16 + G / (64 * 3 ^ 68))
        + epeakE s 68)
    (hs : 191 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m68

theorem threshold_m69 : epeakE 194 69 < (1 + (8 / 3) * (2 / 3) ^ 69) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m69 {s : ℕ} (hs : 194 ≤ s) :
    epeakE s 69 < (1 + (8 / 3) * (2 / 3) ^ 69) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m69

theorem dc_neg_of_ge_m69 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 69)) / 16 + G / (64 * 3 ^ 69))
        + epeakE s 69)
    (hs : 194 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m69

theorem threshold_m70 : epeakE 197 70 < (1 + (8 / 3) * (2 / 3) ^ 70) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m70 {s : ℕ} (hs : 197 ≤ s) :
    epeakE s 70 < (1 + (8 / 3) * (2 / 3) ^ 70) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m70

theorem dc_neg_of_ge_m70 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 70)) / 16 + G / (64 * 3 ^ 70))
        + epeakE s 70)
    (hs : 197 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m70

theorem threshold_m71 : epeakE 199 71 < (1 + (8 / 3) * (2 / 3) ^ 71) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m71 {s : ℕ} (hs : 199 ≤ s) :
    epeakE s 71 < (1 + (8 / 3) * (2 / 3) ^ 71) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m71

theorem dc_neg_of_ge_m71 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 71)) / 16 + G / (64 * 3 ^ 71))
        + epeakE s 71)
    (hs : 199 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m71

end CollatzConjecture.EPeakDcThresholdsExt8
