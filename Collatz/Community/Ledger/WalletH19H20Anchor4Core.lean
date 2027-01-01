import Mathlib.Tactic

-- WalletH19H20 staged slice (WalletH19H20Anchor4Core); distinct interface forms,
-- hypotheses explicit. Concrete certificate/enumeration/
-- incidence/identification NOT established.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.WalletH19H20Anchor4Core

theorem count_arithmetic_4 :
    5056 + 15414 = 20470 ∧ 5056 % 13 = 12 ∧ 15414 % 17 = 12 ∧
    5056 * 15414 = 77933184 := by norm_num

theorem collision_form_4 {s t u : ℚ} (hs : s ≠ 0)
    (h : s * t + 15414 = s * u + 15414) : t = u := by
  have h2 : s * t = s * u := by linarith
  exact mul_left_cancel₀ hs h2

theorem bound_form_4 {m n q : ℕ} (h : q ≤ m * n)
    (hm : m ≤ 5056) (hn : n ≤ 15414) : q ≤ 5056 * 15414 :=
  le_trans h (Nat.mul_le_mul hm hn)

theorem witness_form_4 {P : ℕ → Prop} {bound : ℕ}
    (h : ∃ i, i < bound ∧ P i) : ∃ i, P i := by
  rcases h with ⟨i, _, hi⟩; exact ⟨i, hi⟩

theorem exclusion_form_4 {P : Prop} (h : P → False) : ¬ P :=
  fun hp => h hp

end CollatzConjecture.WalletH19H20Anchor4Core
