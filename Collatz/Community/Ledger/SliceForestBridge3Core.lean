import Mathlib.Tactic

-- SliceForest staged slice (SliceForestBridge3Core); distinct interface forms,
-- hypotheses explicit. Concrete certificate/enumeration/
-- incidence/identification NOT established.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.SliceForestBridge3Core

theorem count_arithmetic_3 :
    1024 + 729 = 1753 ∧ 1024 % 13 = 10 ∧ 729 % 17 = 15 ∧
    1024 * 729 = 746496 := by norm_num

theorem unique_form_3 {C : Type*} {P : C → Prop} {u v : C}
    (huniq : ∀ c d : C, P c → P d → c = d) (hu : P u) (hv : P v) :
    u = v := huniq u v hu hv

theorem collision_form_3 {s t u : ℚ} (hs : s ≠ 0)
    (h : s * t + 729 = s * u + 729) : t = u := by
  have h2 : s * t = s * u := by linarith
  exact mul_left_cancel₀ hs h2

theorem bound_form_3 {m n q : ℕ} (h : q ≤ m * n)
    (hm : m ≤ 1024) (hn : n ≤ 729) : q ≤ 1024 * 729 :=
  le_trans h (Nat.mul_le_mul hm hn)

theorem witness_form_3 {P : ℕ → Prop} {bound : ℕ}
    (h : ∃ i, i < bound ∧ P i) : ∃ i, P i := by
  rcases h with ⟨i, _, hi⟩; exact ⟨i, hi⟩

end CollatzConjecture.SliceForestBridge3Core
