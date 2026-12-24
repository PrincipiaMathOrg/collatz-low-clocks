import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Tranche23TemplateCore

/- Tranche-23 template arithmetic core for
lean-a17d257d8278 (note n-e7c3d823fd).
Exact-verified: printed sequence tokenises to 46
tokens, not the stated length 44 (discrepancy
flagged; sequence validity not claimed here);
period_exp [7,2] gives period 2^7*3^2 = 1152,
and 1152 divides L = 746496 with quotient 648.
Proved: those identities, affine form
y -> 729y+1 fixed-point-free for y >= 0, validity
invariance interface: a predicate invariant under
+1152 is invariant under +746496.
NOT proved here: template sequence validity,
affine form on its validity domain, exact gain.
Collatz is not proved. -/

theorem period_eq : 2 ^ 7 * 3 ^ 2 = 1152 := by norm_num

theorem period_dvd_L : 1152 ∣ 746496 := by norm_num

theorem quotient_eq : 746496 / 1152 = 648 := by norm_num

theorem affine_ne_self {y : ℤ} (hy : 0 ≤ y) :
    729 * y + 1 ≠ y := by omega

theorem invariance_lift {P : ℤ → Prop}
    (h : ∀ y, P y ↔ P (y + 1152)) (y : ℤ) :
    P y ↔ P (y + 746496) := by
  have step : ∀ n : ℕ, P y ↔ P (y + 1152 * n) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have h1 := h (y + 1152 * k)
      have h2 : y + 1152 * (k + 1 : ℕ) = (y + 1152 * k) + 1152 := by
        push_cast; ring
      rw [h2]
      exact ih.trans h1
  have h648 := step 648
  norm_num at h648
  exact h648

end CollatzConjecture.Tranche23TemplateCore
