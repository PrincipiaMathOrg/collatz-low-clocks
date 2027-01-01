import Mathlib.Tactic

-- WalletH19H20 staged slice (WalletH19H20Gate1Core); distinct interface forms,
-- hypotheses explicit. Concrete certificate/enumeration/
-- incidence/identification NOT established.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.WalletH19H20Gate1Core

theorem count_arithmetic_1 :
    5056 + 15414 = 20470 ∧ 5056 % 13 = 12 ∧ 15414 % 17 = 12 ∧
    5056 * 15414 = 77933184 := by norm_num

theorem iff_mp_form_1 {accept direct comparator : Prop}
    (hiff : accept ↔ direct ∨ comparator) (hacc : accept) :
    direct ∨ comparator := hiff.mp hacc

theorem excess_form_1 {B x : ℚ}
    (h : ¬ (5056 : ℚ) * B ≤ x) : x < (5056 : ℚ) * B :=
  not_le.mp h

theorem unique_form_1 {C : Type*} {P : C → Prop} {u v : C}
    (huniq : ∀ c d : C, P c → P d → c = d) (hu : P u) (hv : P v) :
    u = v := huniq u v hu hv

theorem collision_form_1 {s t u : ℚ} (hs : s ≠ 0)
    (h : s * t + 15414 = s * u + 15414) : t = u := by
  have h2 : s * t = s * u := by linarith
  exact mul_left_cancel₀ hs h2

end CollatzConjecture.WalletH19H20Gate1Core
