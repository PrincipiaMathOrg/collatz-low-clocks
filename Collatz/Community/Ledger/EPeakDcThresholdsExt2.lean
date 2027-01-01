import Collatz.Community.Ledger.EPeakDcThresholdsExt

/- [lean-e] PREP do-not-submit until EPeakDcThresholdsExt lands:
thresholds m=16..23 (minimal s1, exact-verified Fractions),
antitone iteration and dc<0 consumer for every s >= s1.
Identification of dc with actual E_peak objects NOT established.
Collatz not proved. -/

set_option maxRecDepth 10000

namespace CollatzConjecture.EPeakDcThresholdsExt2

open CollatzConjecture.EPeakDcScaledAsymptotic (epeakE dc_neg_of_threshold)
open CollatzConjecture.EPeakDcThresholdsExt (epeakE_succ_le)

theorem threshold_m16 : epeakE 50 16 < (1 + (8 / 3) * (2 / 3) ^ 16) / 16 := by
  rw [epeakE]; norm_num

theorem threshold_m17 : epeakE 53 17 < (1 + (8 / 3) * (2 / 3) ^ 17) / 16 := by
  rw [epeakE]; norm_num

theorem threshold_m18 : epeakE 56 18 < (1 + (8 / 3) * (2 / 3) ^ 18) / 16 := by
  rw [epeakE]; norm_num

theorem threshold_m19 : epeakE 58 19 < (1 + (8 / 3) * (2 / 3) ^ 19) / 16 := by
  rw [epeakE]; norm_num

theorem threshold_m20 : epeakE 61 20 < (1 + (8 / 3) * (2 / 3) ^ 20) / 16 := by
  rw [epeakE]; norm_num

theorem threshold_m21 : epeakE 64 21 < (1 + (8 / 3) * (2 / 3) ^ 21) / 16 := by
  rw [epeakE]; norm_num

theorem threshold_m22 : epeakE 67 22 < (1 + (8 / 3) * (2 / 3) ^ 22) / 16 := by
  rw [epeakE]; norm_num

theorem threshold_m23 : epeakE 69 23 < (1 + (8 / 3) * (2 / 3) ^ 23) / 16 := by
  rw [epeakE]; norm_num

/-- Antitone iteration of `epeakE_succ_le`. -/
theorem epeakE_antitone {a b m : ℕ} (h : a ≤ b) : epeakE b m ≤ epeakE a m := by
  refine Nat.le_induction (le_refl _) ?_ b h
  intro n _ ih
  exact le_trans (epeakE_succ_le n m) ih

/-- Consumer: a threshold at `s1` gives `dc < 0` at every `s >= s1`,
given the sandwich upper bound at `s` and `1/3 <= G`. -/
theorem dc_neg_of_ge {s m delta s1 : ℕ} {G dc : ℝ}
    (hG1 : 1 / 3 ≤ G)
    (hupper : dc / ((3 / 4) ^ s / 2 ^ delta)
      ≤ -((1 + 2 * ((1 + G) * (2 / 3) ^ m)) / 16 + G / (64 * 3 ^ m))
        + epeakE s m)
    (hs : s1 ≤ s)
    (hthr : epeakE s1 m < (1 + (8 / 3) * (2 / 3) ^ m) / 16) :
    dc < 0 :=
  dc_neg_of_threshold hG1 hupper
    (lt_of_le_of_lt (epeakE_antitone hs) hthr)

theorem epeakE_lt_of_ge_m16 {s : ℕ} (hs : 50 ≤ s) :
    epeakE s 16 < (1 + (8 / 3) * (2 / 3) ^ 16) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m16

theorem epeakE_lt_of_ge_m17 {s : ℕ} (hs : 53 ≤ s) :
    epeakE s 17 < (1 + (8 / 3) * (2 / 3) ^ 17) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m17

theorem epeakE_lt_of_ge_m18 {s : ℕ} (hs : 56 ≤ s) :
    epeakE s 18 < (1 + (8 / 3) * (2 / 3) ^ 18) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m18

theorem epeakE_lt_of_ge_m19 {s : ℕ} (hs : 58 ≤ s) :
    epeakE s 19 < (1 + (8 / 3) * (2 / 3) ^ 19) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m19

theorem epeakE_lt_of_ge_m20 {s : ℕ} (hs : 61 ≤ s) :
    epeakE s 20 < (1 + (8 / 3) * (2 / 3) ^ 20) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m20

theorem epeakE_lt_of_ge_m21 {s : ℕ} (hs : 64 ≤ s) :
    epeakE s 21 < (1 + (8 / 3) * (2 / 3) ^ 21) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m21

theorem epeakE_lt_of_ge_m22 {s : ℕ} (hs : 67 ≤ s) :
    epeakE s 22 < (1 + (8 / 3) * (2 / 3) ^ 22) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m22

theorem epeakE_lt_of_ge_m23 {s : ℕ} (hs : 69 ≤ s) :
    epeakE s 23 < (1 + (8 / 3) * (2 / 3) ^ 23) / 16 :=
  lt_of_le_of_lt (epeakE_antitone hs) threshold_m23

end CollatzConjecture.EPeakDcThresholdsExt2
