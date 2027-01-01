import Collatz.Community.Ledger.EPeakDcThresholdsExt6

/- [lean-e] dc sign thresholds m=56..63 (minimal s1 exact-verified),
all-s corollaries and dc_neg consumers. B-B0/P bounds and fac/dc
identification NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt7

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m56 : epeakE 159 56 < (1 + (8 / 3) * (2 / 3) ^ 56) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m56 {s : ℕ} (hs : 159 ≤ s) :
    epeakE s 56 < (1 + (8 / 3) * (2 / 3) ^ 56) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m56

theorem dc_neg_of_ge_m56 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 56)) / 16 + G / (64 * 3 ^ 56))
        + epeakE s 56)
    (hs : 159 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m56

theorem threshold_m57 : epeakE 161 57 < (1 + (8 / 3) * (2 / 3) ^ 57) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m57 {s : ℕ} (hs : 161 ≤ s) :
    epeakE s 57 < (1 + (8 / 3) * (2 / 3) ^ 57) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m57

theorem dc_neg_of_ge_m57 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 57)) / 16 + G / (64 * 3 ^ 57))
        + epeakE s 57)
    (hs : 161 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m57

theorem threshold_m58 : epeakE 164 58 < (1 + (8 / 3) * (2 / 3) ^ 58) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m58 {s : ℕ} (hs : 164 ≤ s) :
    epeakE s 58 < (1 + (8 / 3) * (2 / 3) ^ 58) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m58

theorem dc_neg_of_ge_m58 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 58)) / 16 + G / (64 * 3 ^ 58))
        + epeakE s 58)
    (hs : 164 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m58

theorem threshold_m59 : epeakE 167 59 < (1 + (8 / 3) * (2 / 3) ^ 59) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m59 {s : ℕ} (hs : 167 ≤ s) :
    epeakE s 59 < (1 + (8 / 3) * (2 / 3) ^ 59) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m59

theorem dc_neg_of_ge_m59 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 59)) / 16 + G / (64 * 3 ^ 59))
        + epeakE s 59)
    (hs : 167 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m59

theorem threshold_m60 : epeakE 169 60 < (1 + (8 / 3) * (2 / 3) ^ 60) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m60 {s : ℕ} (hs : 169 ≤ s) :
    epeakE s 60 < (1 + (8 / 3) * (2 / 3) ^ 60) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m60

theorem dc_neg_of_ge_m60 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 60)) / 16 + G / (64 * 3 ^ 60))
        + epeakE s 60)
    (hs : 169 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m60

theorem threshold_m61 : epeakE 172 61 < (1 + (8 / 3) * (2 / 3) ^ 61) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m61 {s : ℕ} (hs : 172 ≤ s) :
    epeakE s 61 < (1 + (8 / 3) * (2 / 3) ^ 61) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m61

theorem dc_neg_of_ge_m61 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 61)) / 16 + G / (64 * 3 ^ 61))
        + epeakE s 61)
    (hs : 172 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m61

theorem threshold_m62 : epeakE 175 62 < (1 + (8 / 3) * (2 / 3) ^ 62) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m62 {s : ℕ} (hs : 175 ≤ s) :
    epeakE s 62 < (1 + (8 / 3) * (2 / 3) ^ 62) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m62

theorem dc_neg_of_ge_m62 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 62)) / 16 + G / (64 * 3 ^ 62))
        + epeakE s 62)
    (hs : 175 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m62

theorem threshold_m63 : epeakE 178 63 < (1 + (8 / 3) * (2 / 3) ^ 63) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m63 {s : ℕ} (hs : 178 ≤ s) :
    epeakE s 63 < (1 + (8 / 3) * (2 / 3) ^ 63) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m63

theorem dc_neg_of_ge_m63 {s delta : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ 63)) / 16 + G / (64 * 3 ^ 63))
        + epeakE s 63)
    (hs : 178 ≤ s) : dc < 0 :=
  dc_neg_of_ge hG1 hupper hs threshold_m63

end CollatzConjecture.EPeakDcThresholdsExt7
