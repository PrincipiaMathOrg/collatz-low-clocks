import Mathlib.Tactic

-- SliceForest staged slice (SliceForestLedger2Core); distinct interface forms,
-- hypotheses explicit. Concrete certificate/enumeration/
-- incidence/identification NOT established.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.SliceForestLedger2Core

theorem count_arithmetic_2 :
    1024 + 729 = 1753 ∧ 1024 % 13 = 10 ∧ 729 % 17 = 15 ∧
    1024 * 729 = 746496 := by norm_num

theorem excess_form_2 {B x : ℚ}
    (h : ¬ (1024 : ℚ) * B ≤ x) : x < (1024 : ℚ) * B :=
  not_le.mp h

theorem unique_form_2 {C : Type*} {P : C → Prop} {u v : C}
    (huniq : ∀ c d : C, P c → P d → c = d) (hu : P u) (hv : P v) :
    u = v := huniq u v hu hv

theorem collision_form_2 {s t u : ℚ} (hs : s ≠ 0)
    (h : s * t + 729 = s * u + 729) : t = u := by
  have h2 : s * t = s * u := by linarith
  exact mul_left_cancel₀ hs h2

theorem bound_form_2 {m n q : ℕ} (h : q ≤ m * n)
    (hm : m ≤ 1024) (hn : n ≤ 729) : q ≤ 1024 * 729 :=
  le_trans h (Nat.mul_le_mul hm hn)

end CollatzConjecture.SliceForestLedger2Core
