import Mathlib

namespace CollatzConjecture.SixFiniteInverseObstructions

open Finset

/-- Six-fixture exhaustion: if none of the six fixtures has a positive
inverse within its stated clock bound, no fixture supplies one.
Fixture/checker absence is an explicit hypothesis. -/
theorem six_fixtures_no_inverse {fixture : Type*}
    (fixtures : Finset fixture)
    (hcard : fixtures.card = 6)
    (bound : fixture → ℕ)
    (inverseAt : fixture → ℕ → ℕ → Prop)
    (habsent : ∀ f ∈ fixtures, ∀ w j,
      0 < w → j ≤ bound f → ¬ inverseAt f w j) :
    ¬ ∃ f ∈ fixtures, ∃ w j,
      0 < w ∧ j ≤ bound f ∧ inverseAt f w j := by
  rintro ⟨f, hf, w, j, hw, hj, hinv⟩
  exact habsent f hf w j hw hj hinv

/-- Clock-bound separation in the part statement: bounds `59` and `66`
differ by seven clocks. -/
theorem bound_gap : 66 - 59 = 7 := by norm_num

/-- Positive inverse cannot be zero. -/
theorem positive_inverse_ne_zero {w : ℕ} (hw : 0 < w) : w ≠ 0 :=
  Nat.pos_iff_ne_zero.mp hw

/-- Unit-price cost restriction in abstract form: coefficient cost at
most one and strictly above one are incompatible. -/
theorem unit_price_incompatible {cost : ℝ}
    (hunit : cost ≤ 1) (habove : 1 < cost) : False :=
  not_lt_of_ge hunit habove

end CollatzConjecture.SixFiniteInverseObstructions
