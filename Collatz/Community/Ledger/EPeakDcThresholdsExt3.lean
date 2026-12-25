import Collatz.Community.Ledger.EPeakDcThresholdsExt2

/- [lean-e] PREP do-not-submit until EPeakDcThresholdsExt2 lands:
thresholds m=24..31 (minimal s1, exact-verified Fractions) with
all-s>=s1 corollaries via epeakE_antitone. Identification of dc
with actual E_peak objects NOT established. Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt3

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE)
open CollatzConjecture.EPeakDcThresholdsExt2 (epeakE_antitone dc_neg_of_ge)

theorem threshold_m24 : epeakE 72 24 < (1 + (8 / 3) * (2 / 3) ^ 24) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m24 {s : ℕ} (hs : 72 ≤ s) :
    epeakE s 24 < (1 + (8 / 3) * (2 / 3) ^ 24) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m24

theorem threshold_m25 : epeakE 75 25 < (1 + (8 / 3) * (2 / 3) ^ 25) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m25 {s : ℕ} (hs : 75 ≤ s) :
    epeakE s 25 < (1 + (8 / 3) * (2 / 3) ^ 25) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m25

theorem threshold_m26 : epeakE 77 26 < (1 + (8 / 3) * (2 / 3) ^ 26) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m26 {s : ℕ} (hs : 77 ≤ s) :
    epeakE s 26 < (1 + (8 / 3) * (2 / 3) ^ 26) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m26

theorem threshold_m27 : epeakE 80 27 < (1 + (8 / 3) * (2 / 3) ^ 27) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m27 {s : ℕ} (hs : 80 ≤ s) :
    epeakE s 27 < (1 + (8 / 3) * (2 / 3) ^ 27) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m27

theorem threshold_m28 : epeakE 83 28 < (1 + (8 / 3) * (2 / 3) ^ 28) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m28 {s : ℕ} (hs : 83 ≤ s) :
    epeakE s 28 < (1 + (8 / 3) * (2 / 3) ^ 28) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m28

theorem threshold_m29 : epeakE 85 29 < (1 + (8 / 3) * (2 / 3) ^ 29) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m29 {s : ℕ} (hs : 85 ≤ s) :
    epeakE s 29 < (1 + (8 / 3) * (2 / 3) ^ 29) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m29

theorem threshold_m30 : epeakE 88 30 < (1 + (8 / 3) * (2 / 3) ^ 30) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m30 {s : ℕ} (hs : 88 ≤ s) :
    epeakE s 30 < (1 + (8 / 3) * (2 / 3) ^ 30) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m30

theorem threshold_m31 : epeakE 91 31 < (1 + (8 / 3) * (2 / 3) ^ 31) / 16 := by
  rw [epeakE]; norm_num

theorem epeakE_lt_of_ge_m31 {s : ℕ} (hs : 91 ≤ s) :
    epeakE s 31 < (1 + (8 / 3) * (2 / 3) ^ 31) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m31

end CollatzConjecture.EPeakDcThresholdsExt3
