import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.PsiArgminCore

/- Psi argmin structure core for lean-902bdd18cf0a.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem ratio_pos : (0:ℚ) < 16/65 := by norm_num
theorem ratio_lt_one : (16:ℚ)/65 < 1 := by norm_num
theorem ratio_sq : ((16:ℚ)/65)^2 = 256/4225 := by norm_num
theorem ratio_cube : ((16:ℚ)/65)^3 = 4096/274625 := by norm_num
theorem step_bound {a b : ℚ} (h : (16:ℚ)/65 * a ≤ b) (ha : 0 ≤ a) :
    0 ≤ b := le_trans (by positivity) h
theorem two_step {a b c : ℚ} (h1 : (16:ℚ)/65 * a ≤ b)
    (h2 : (16:ℚ)/65 * b ≤ c) (ha : 0 ≤ a) :
    ((16:ℚ)/65)^2 * a ≤ c := by
  have hb : 0 ≤ b := le_trans (by positivity) h1
  calc ((16:ℚ)/65)^2 * a = (16/65) * ((16/65) * a) := by ring
    _ ≤ (16/65) * b := by
        apply mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ c := h2
theorem noninc_trans {a b c : ℚ} (h1 : b ≤ a) (h2 : c ≤ b) : c ≤ a :=
  le_trans h2 h1
theorem argmin_le {m : ℕ → ℚ} {nu t : ℕ}
    (h : ∀ s, m nu ≤ m s) : m nu ≤ m t := h t
theorem argmin_unique_le {m : ℕ → ℚ} {nu t : ℕ}
    (h : ∀ s, m nu ≤ m s) (h2 : m t ≤ m nu) : m t = m nu :=
  le_antisymm h2 (h t)
theorem dead_extra {nu : ℕ} (h : nu ≤ 1) : nu = 0 ∨ nu = 1 := by omega

end CollatzConjecture.PsiArgminCore
