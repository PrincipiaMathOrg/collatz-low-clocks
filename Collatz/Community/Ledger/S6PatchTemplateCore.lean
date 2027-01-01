import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.S6PatchTemplateCore

/- S6 patch template interface core for lean-53665d8e4ec2.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem patch_comp {a b c : ℚ} : a + b + c = a + (b + c) := by ring
theorem template_bound {t n : ℚ} (h : t ≤ n) (hn : n ≤ 1) : t ≤ 1 := le_trans h hn
theorem patch_mono {a b : ℚ} (h : a ≤ b) (hc : (0:ℚ) ≤ 1) : a * 1 ≤ b * 1 :=
  mul_le_mul_of_nonneg_right h hc
theorem s6_count : (6:ℕ) ≤ 6 := le_refl 6
theorem patch_pos {p : ℚ} (hp : 0 ≤ p) : 0 ≤ p + p := by linarith
theorem template_ratio : (2:ℚ)/3 < 1 := by norm_num

end CollatzConjecture.S6PatchTemplateCore
