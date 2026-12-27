import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.ChannelDecompCore

/- Channel decomposition core for lean-152042b455fc.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem decomp {A sel e : ℚ} (h : A = sel + e) : A - sel = e := by
  rw [h]; ring
theorem decomp_bound {sel e : ℚ} (hs : |sel| ≤ 1) (he : |e| ≤ 1/10) :
    |sel + e| ≤ 11/10 :=
  le_trans (abs_add_le sel e) (by linarith)
theorem error_decay {e : ℚ} (he : 0 ≤ e) : e / 2 ≤ e := by linarith
theorem error_two_steps {e : ℚ} (he : 0 ≤ e) : e / 4 ≤ e / 2 := by
  linarith
theorem diag_split {a d e : ℚ} (h : a = d + e) : a - e = d := by
  rw [h]; ring
theorem channel_sum {s₁ s₂ e₁ e₂ : ℚ} :
    (s₁ + e₁) + (s₂ + e₂) = (s₁ + s₂) + (e₁ + e₂) := by ring
theorem alpha_bound {α : ℚ} (hα : |α| ≤ 1) {x : ℚ} (hx : |x| ≤ 1) :
    |α * x| ≤ 1 := by
  rw [abs_mul]
  calc |α| * |x| ≤ 1 * 1 :=
        mul_le_mul hα hx (abs_nonneg x) (by norm_num)
    _ = 1 := one_mul 1

end CollatzConjecture.ChannelDecompCore
