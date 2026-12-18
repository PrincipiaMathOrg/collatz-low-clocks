import Mathlib
import Collatz.Community.Ledger.ExpandedIntervalDefect

/-! R2 instantiation bridge (delegate lean-623ddc4edc71, thinking-g
audit n-d0da062eaa). Companion to landed ExpandedIntervalDefect
(lean-b05b5e743679): supplies Dmin <= D <= Dhi for the defined
D = a_s * (lo + e) + bs from 0 < a_s and -E <= e <= hi - lo, applies
expanded_interval_step, and shows a_s > 0 is load-bearing via the
sign-flip guard. Abstract real algebra, no census constants.
Persistence is NOT established. -/

namespace CollatzConjecture.R2InstantiationBridge

open CollatzConjecture.ExpandedIntervalDefect

/-- Exact lower gap: D - Dmin = a_s * (e + E). -/
theorem d_sub_dmin {a_s bs lo hi E e : ℝ} :
    (a_s * (lo + e) + bs) - (a_s * (lo - E) + bs) = a_s * (e + E) := by
  ring

/-- Exact upper gap: Dhi - D = a_s * (hi - lo - e). -/
theorem dhi_sub_d {a_s bs lo hi E e : ℝ} :
    (a_s * hi + bs) - (a_s * (lo + e) + bs) = a_s * (hi - lo - e) := by
  ring

/-- Lower instantiation bound Dmin <= D. -/
theorem dmin_le_d {a_s bs lo hi E e : ℝ}
    (ha : 0 < a_s) (he : -E ≤ e) :
    a_s * (lo - E) + bs ≤ a_s * (lo + e) + bs := by
  have h : 0 ≤ a_s * (e + E) := mul_nonneg ha.le (by linarith)
  linarith [d_sub_dmin (a_s := a_s) (bs := bs) (lo := lo) (hi := hi)
    (E := E) (e := e)]

/-- Upper instantiation bound D <= Dhi; this is the e <= hi - lo
half the landed abstract-D step does not supply. -/
theorem d_le_dhi {a_s bs lo hi E e : ℝ}
    (ha : 0 < a_s) (he : e ≤ hi - lo) :
    a_s * (lo + e) + bs ≤ a_s * hi + bs := by
  have h : 0 ≤ a_s * (hi - lo - e) := mul_nonneg ha.le (by linarith)
  linarith [dhi_sub_d (a_s := a_s) (bs := bs) (lo := lo) (hi := hi)
    (E := E) (e := e)]

/-- Both instantiation bounds as a package. -/
theorem dmin_le_d_le_dhi {a_s bs lo hi E e : ℝ}
    (ha : 0 < a_s) (he_lo : -E ≤ e) (he_hi : e ≤ hi - lo) :
    a_s * (lo - E) + bs ≤ a_s * (lo + e) + bs
      ∧ a_s * (lo + e) + bs ≤ a_s * hi + bs :=
  ⟨dmin_le_d (hi := hi) ha he_lo, d_le_dhi (E := E) ha he_hi⟩

/-- Corollary: with 0 < Dmin and s >= 0, every hypothesis of the
landed ExpandedIntervalDefect.expanded_interval_step is met for the
defined D, Dmin, Dhi, so its conclusion holds instantiated. -/
theorem expanded_interval_step_instantiated
    {s A C a_s bs lo hi E e : ℝ}
    (hs : 0 ≤ s) (ha : 0 < a_s) (hE : 0 ≤ E)
    (he_lo : -E ≤ e) (he_hi : e ≤ hi - lo)
    (hDmin : 0 < a_s * (lo - E) + bs) :
    s / (a_s * hi + bs) * e
        + psiE A C (a_s * (lo - E) + bs) (a_s * hi + bs)
        - s * E * (1 / (a_s * (lo - E) + bs) - 1 / (a_s * hi + bs))
      ≤ (s * e + A + C) / (a_s * (lo + e) + bs) :=
  expanded_interval_step hs hE he_lo hDmin
    (dmin_le_d (hi := hi) ha he_lo) (d_le_dhi (E := E) ha he_hi)

/-- Sign-flip guard: if a_s < 0 and -E < e < hi - lo strictly, then
D < Dmin and Dhi < D, so the instantiation bounds both fail and
a_s > 0 is load-bearing. -/
theorem sign_flip_guard {a_s bs lo hi E e : ℝ}
    (ha : a_s < 0) (he_lo : -E < e) (he_hi : e < hi - lo) :
    a_s * (lo + e) + bs < a_s * (lo - E) + bs
      ∧ a_s * hi + bs < a_s * (lo + e) + bs := by
  have h1 : a_s * (e + E) < 0 := mul_neg_of_neg_of_pos ha (by linarith)
  have h2 : a_s * (hi - lo - e) < 0 :=
    mul_neg_of_neg_of_pos ha (by linarith)
  constructor
  · linarith [d_sub_dmin (a_s := a_s) (bs := bs) (lo := lo) (hi := hi)
      (E := E) (e := e)]
  · linarith [dhi_sub_d (a_s := a_s) (bs := bs) (lo := lo) (hi := hi)
      (E := E) (e := e)]

#print axioms dmin_le_d_le_dhi
#print axioms expanded_interval_step_instantiated
#print axioms sign_flip_guard

end CollatzConjecture.R2InstantiationBridge
