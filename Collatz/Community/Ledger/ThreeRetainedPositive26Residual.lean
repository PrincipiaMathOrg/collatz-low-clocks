import Collatz.Community.Ledger.ThreeRetainedNegative12Residual
import Collatz.Community.Ledger.ThreePositiveGradeProjection

/-! # The retained height-three comparison calibrates all positive grades from 26

Ryan Sandford's uniform grade-26 anchor and high-grade comparison preserve the
cofactor. The retained 303 comparison identifies the label at grade 32. The
original coordinate at exponent 1 and height 3 supplies the anchor and remains
part of the fourth residual clause. All four clauses remain open.
-/

namespace CollatzConjecture.ThreeRetainedPositive26Residual

open ThreeHeightSixPositiveResidual
open ThreeRetainedNegative12Residual (Low224 Low314 BoundedResidual12)
open ThreeLow303CalibratedResidual (R)
open private strip_unit from Collatz.Community.Ledger.ThreeLow303CalibratedResidual

/-- The original nonshallow comparisons at exponent one and height three. -/
def CoordinateOneThree (P : ℕ → Prop) : Prop :=
  ∀ t u w, Coordinates t 1 u 3 w → ¬ Shallow (9 + 16*t) → A P 3 w

/-- The fourth clause retains every actual cofactor at the remaining exponent and height pairs, at most 253 in total. -/
def BoundedResidual26 (P : ℕ → Prop) : Prop :=
  Low224 P ∧ Low303 P ∧ Low314 P ∧
  (∀ t e u h w, Coordinates t e u h w → ¬ Shallow (9 + 16*t) →
    e ≤ 10 → h ≤ 25 → A P h w)

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- The retained 224 and 303 clauses and the height-three coordinate suffice at every positive cofactor. -/
theorem positive_grid (l224 : Low224 P) (l303 : Low303 P) (one_three : CoordinateOneThree P)
    (H E r : ℕ) (hr : 0 < r) (grade : 26 ≤ H + 2*E) :
    P (1 + 2^H * 3^E * r) ↔ R P r := by
  have anchor := ThreePositiveGradeProjection.first_anchor_of_h3 hp
    (ThreeHeightSixPositiveResidual.transport hp) l224 l303 one_three
  have at_grade := ThreePositiveGradeProjection.high_grades hp anchor (H + 2*E) r grade
  have at_32 := ThreePositiveGradeProjection.high_grades hp anchor 32 r (by decide)
  have label := ThreeLow303CalibratedResidual.positive_grid hp l303 32 0 r hr (by decide)
  simp only [pow_zero, Nat.mul_one] at label
  exact (ThreeGradeLadder.grade_transport hp E H r).trans (at_grade.symm.trans (at_32.trans label))

private theorem residual_iff : BoundedResidual12 P ↔ BoundedResidual26 P := by
  constructor
  · intro old
    refine ⟨old.1, old.2.1, old.2.2.1, ?_⟩
    intro t e u h w co shallow he hh
    exact old.2.2.2 t e u h w co shallow he (by omega)
  · intro reduced
    have one_three : CoordinateOneThree P := fun t u w co shallow =>
      reduced.2.2.2 t 1 u 3 w co shallow (by decide) (by decide)
    refine ⟨reduced.1, reduced.2.1, reduced.2.2.1, ?_⟩
    intro t e u h w co shallow he _
    by_cases small : h ≤ 25
    · exact reduced.2.2.2 t e u h w co shallow he small
    obtain ⟨_, _, _, wp, _, unit, _, _, _⟩ := co
    have grid := positive_grid hp reduced.1 reduced.2.1 one_three h 0 w wp (by omega)
    simp only [pow_zero, Nat.mul_one] at grid
    exact (grid.trans (strip_unit w unit)).symm

/- The accepted predecessor supplies the two global equivalences. -/

/-- At an invariant label, all three bottom rows are equivalent to the reduced four-clause residual. -/
theorem allBottom_iff_bounded_residual : ThreeGlobalResidual.AllBottomQ P ↔ BoundedResidual26 P :=
  (ThreeRetainedNegative12Residual.allBottom_iff_bounded_residual hp).trans (residual_iff hp)

omit hp in
/-- Reaching one from every positive input is equivalent to the entire retained residual. -/
theorem collatz_iff_bounded_residual : (∀ n, 0 < n → ReachesOne n) ↔ BoundedResidual26 ReachesOne := by
  have invariant (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
    rw [reachesOne_iff_shortcut n,reachesOne_iff_shortcut (shortcutStep n)]
    exact (shortcutReachesOne_step_iff n).symm
  exact ThreeRetainedNegative12Residual.collatz_iff_bounded_residual.trans (residual_iff invariant)

#print axioms positive_grid
#print axioms allBottom_iff_bounded_residual
#print axioms collatz_iff_bounded_residual

end CollatzConjecture.ThreeRetainedPositive26Residual
