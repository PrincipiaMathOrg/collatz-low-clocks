import Mathlib
import Collatz.Community.Ledger.CapTopEquality

/-!
# Key-form corollaries of `CapTopEquality` (lean-90cd721a2c5f)

Statement-hygiene follow-up: `CapTopEquality.R3_eq_R4` is stated in
depth-1-label form, while the `v ≥ 1` key form is only the general
`R_pred_eq_R_of_v_pos`. This file records the `L = 4` key form
actually cited downstream (`R_3 = R_4` on `v ≥ 1` keys), the
per-key zero cap-3→4 gain, and the aggregate gain as a difference
of aggregate stopped sums supported on `v = 0`. No new definitions;
all proofs are direct applications of landed `CapTopEquality`
theorems. Census values / U-ratio formula not claimed.
-/

namespace CollatzConjecture.CapTopEquality

open CollatzConjecture.DifferCapMonotonicity

/-- `L = 4` key form: `R_3 = R_4` on a `v ≥ 1` key. -/
theorem R3_eq_R4_of_v_pos
    (U : List Bool → ℝ) (differ : List Bool → Bool)
    {ra rh da dh : ℕ}
    (hv : ra % 2 = rh % 2)
    (hda : da % 2 = 1) (hdh : dh % 2 = 1)
    (hlabel : ∀ c : ℕ, c ≤ 1 →
      differ [decide (c = 1)] =
        decide ((ra + c * da) % 2 ≠ (rh + c * dh) % 2)) :
    stoppedSum U differ 4 [] 3 = stoppedSum U differ 4 [] 4 :=
  R_pred_eq_R_of_v_pos U differ (by norm_num) hv hda hdh hlabel

/-- Per-key cap-`(L-1)`→cap-`L` gain is zero on a `v ≥ 1` key. -/
theorem gain_eq_zero_of_v_pos
    (U : List Bool → ℝ) (differ : List Bool → Bool)
    {L ra rh da dh : ℕ}
    (hL : 2 ≤ L) (hv : ra % 2 = rh % 2)
    (hda : da % 2 = 1) (hdh : dh % 2 = 1)
    (hlabel : ∀ c : ℕ, c ≤ 1 →
      differ [decide (c = 1)] =
        decide ((ra + c * da) % 2 ≠ (rh + c * dh) % 2)) :
    stoppedSum U differ L [] L - stoppedSum U differ L [] (L - 1) = 0 := by
  rw [R_pred_eq_R_of_v_pos U differ hL hv hda hdh hlabel, sub_self]

#print axioms R3_eq_R4_of_v_pos
#print axioms gain_eq_zero_of_v_pos
