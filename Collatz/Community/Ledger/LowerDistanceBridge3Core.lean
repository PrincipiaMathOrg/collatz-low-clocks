import Mathlib.Tactic

-- LowerDistance staged slice (LowerDistanceBridge3Core); distinct interface forms,
-- hypotheses explicit. Concrete certificate/enumeration/
-- incidence/identification NOT established.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.LowerDistanceBridge3Core

theorem count_arithmetic_3 :
    31 + 243 = 274 ∧ 31 % 13 = 5 ∧ 243 % 17 = 5 ∧
    31 * 243 = 7533 := by norm_num

theorem unique_form_3 {C : Type*} {P : C → Prop} {u v : C}
    (huniq : ∀ c d : C, P c → P d → c = d) (hu : P u) (hv : P v) :
    u = v := huniq u v hu hv

theorem collision_form_3 {s t u : ℚ} (hs : s ≠ 0)
    (h : s * t + 243 = s * u + 243) : t = u := by
  have h2 : s * t = s * u := by linarith
  exact mul_left_cancel₀ hs h2

theorem bound_form_3 {m n q : ℕ} (h : q ≤ m * n)
    (hm : m ≤ 31) (hn : n ≤ 243) : q ≤ 31 * 243 :=
  le_trans h (Nat.mul_le_mul hm hn)

theorem witness_form_3 {P : ℕ → Prop} {bound : ℕ}
    (h : ∃ i, i < bound ∧ P i) : ∃ i, P i := by
  rcases h with ⟨i, _, hi⟩; exact ⟨i, hi⟩

end CollatzConjecture.LowerDistanceBridge3Core
