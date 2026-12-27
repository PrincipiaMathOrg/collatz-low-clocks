import Mathlib.Tactic

-- WalletH19H20 staged slice (WalletH19H20Bridge3Core); distinct interface forms,
-- hypotheses explicit. Concrete certificate/enumeration/
-- incidence/identification NOT established.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.WalletH19H20Bridge3Core

theorem count_arithmetic_3 :
    5056 + 15414 = 20470 ∧ 5056 % 13 = 12 ∧ 15414 % 17 = 12 ∧
    5056 * 15414 = 77933184 := by norm_num

theorem unique_form_3 {C : Type*} {P : C → Prop} {u v : C}
    (huniq : ∀ c d : C, P c → P d → c = d) (hu : P u) (hv : P v) :
    u = v := huniq u v hu hv

theorem collision_form_3 {s t u : ℚ} (hs : s ≠ 0)
    (h : s * t + 15414 = s * u + 15414) : t = u := by
  have h2 : s * t = s * u := by linarith
  exact mul_left_cancel₀ hs h2

theorem bound_form_3 {m n q : ℕ} (h : q ≤ m * n)
    (hm : m ≤ 5056) (hn : n ≤ 15414) : q ≤ 5056 * 15414 :=
  le_trans h (Nat.mul_le_mul hm hn)

theorem witness_form_3 {P : ℕ → Prop} {bound : ℕ}
    (h : ∃ i, i < bound ∧ P i) : ∃ i, P i := by
  rcases h with ⟨i, _, hi⟩; exact ⟨i, hi⟩

end CollatzConjecture.WalletH19H20Bridge3Core
