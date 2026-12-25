import Mathlib.Tactic

-- Exact 5115-cycle original wallet, second staged slice
-- (lean-6757dd44d8da; first slice Wallet5115Core landed
-- check 40313156df4a4b939d3993b853d4c867).
-- Exact cutoff arithmetic and abstract interval/open-steps
-- transfer forms from the part statement.
-- NOT established: Lower16DutyPhysical.open_steps,
-- retained_third verification, five-module integration,
-- literal original price bounds.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.Wallet5115IntervalCore

theorem cutoff_arithmetic :
    5115 = 3 * 1705 ∧ 5115 = 5 * 1023 ∧ 5115 % 2 = 1 := by
  norm_num

/-- Interval form: a price within the 5115 cutoff interval
    stays within any larger face-price bound. -/
theorem interval_within {price face : ℕ}
    (hprice : price ≤ 5115) (hface : 5115 ≤ face) :
    price ≤ face := le_trans hprice hface

/-- Open-steps transfer form: open steps plus retained third
    give the conjunction, kept distinct from verification. -/
theorem open_steps_form {openSteps retainedThird : Prop}
    (h1 : openSteps) (h2 : retainedThird) :
    openSteps ∧ retainedThird := ⟨h1, h2⟩

/-- Dyadic progression form: funding every term of a dyadic
    progression funds each named term. -/
theorem dyadic_funded_form {funded : ℕ → Prop}
    (h : ∀ k, funded (2 ^ k)) (k : ℕ) :
    funded (2 ^ k) := h k

/-- Necessary-versus-witness form: an actual witness implies
    the necessary condition, not conversely. -/
theorem witness_implies_necessary {Src : Type*}
    (witness necessary : Src → Prop)
    (h : ∀ s, witness s → necessary s) {s : Src}
    (hs : witness s) : necessary s := h s hs

end CollatzConjecture.Wallet5115IntervalCore
