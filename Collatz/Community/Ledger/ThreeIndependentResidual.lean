import Collatz.Community.Ledger.OriginalPaidRayResidual
import Collatz.Community.Ledger.TriplingUnpaidSparseResidual

/-! # The original Three residual after all independent shortcut meetings -/
namespace CollatzConjecture.ThreeIndependentResidual

open Function OriginalCallbackMixedTower OriginalPaidRayResidual
open TriplingUnpaidSparseResidual (Meet meet_sound)
open private controls from Collatz.Community.Ledger.OriginalPaidRayResidual

/-- The original equal-clock residual, with its guards strengthened to absence
of an ordinary meeting at any pair of independent clocks. -/
def ResidualMixed (P : ℕ → Prop) : Prop :=
  (∀ k j n : ℕ, n % 2 = 1 → 56 + 72*k = 2^j*n → ¬(j = 20 ∨ 22 ≤ j) →
    ¬ Meet (244 + 288*k) →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244 + 288*k) →
    Mixed P 4 (61 + 72*k)) ∧
  (∀ i a n : ℕ, n % 2 = 1 → 272 + 432*i = 2^a*n → ¬(a = 37 ∨ a = 39 ∨ 41 ≤ a) →
    ¬ Meet (91 + 144*i) →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P (91 + 144*i) →
    Mixed P 2 (91 + 144*i)) ∧
  (∀ k a n : ℕ, n % 2 = 1 → 46 + 162*k = 2^a*n → ¬(a = 38 ∨ a = 40 ∨ 42 ≤ a) →
    ¬ Meet (82 + 288*k) →
    TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82 + 288*k) →
    Mixed P 3 (41 + 144*k))

theorem meet_of_merged {B : ℕ} (same : Merged B) : Meet B := by
  obtain ⟨t, ht⟩ := same
  exact ⟨t, t, ht⟩

/-- Allowing independent clocks discharges additional requests at the unchanged
original rank and own-height guards. -/
theorem equal_clock_iff_independent {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) :
    OriginalPaidRayResidual.ResidualMixed P ↔ ResidualMixed P := by
  constructor
  · rintro ⟨r224, r303, r314⟩
    exact ⟨fun k j n odd fac height no below =>
        r224 k j n odd fac height (fun same => no (meet_of_merged same)) below,
      fun i a n odd fac height no below =>
        r303 i a n odd fac height (fun same => no (meet_of_merged same)) below,
      fun k a n odd fac height no below =>
        r314 k a n odd fac height (fun same => no (meet_of_merged same)) below⟩
  · rintro ⟨r224, r303, r314⟩
    refine ⟨?_, ?_, ?_⟩
    · intro k j n odd fac height _ below
      by_cases h : Meet (244 + 288*k)
      · exact (bottom_iff hp k).1.mp (meet_sound hp h)
      · exact r224 k j n odd fac height h below
    · intro i a n odd fac height _ below
      by_cases h : Meet (91 + 144*i)
      · exact (bottom_iff hp i).2.1.mp (meet_sound hp h)
      · exact r303 i a n odd fac height h below
    · intro k a n odd fac height _ below
      by_cases h : Meet (82 + 288*k)
      · exact (bottom_iff hp k).2.2.mp (meet_sound hp h)
      · exact r314 k a n odd fac height h below

theorem collatz_iff_residual :
    (∀ n, 0 < n → ReachesOne n) ↔ ResidualMixed ReachesOne := by
  have hp (n : ℕ) : ReachesOne n ↔ ReachesOne (shortcutStep n) := by
    rw [reachesOne_iff_shortcut n, reachesOne_iff_shortcut (shortcutStep n)]
    exact (shortcutReachesOne_step_iff n).symm
  exact OriginalPaidRayResidual.collatz_iff_residual.trans (equal_clock_iff_independent hp)

set_option maxRecDepth 4096 in
/-- Explicit unequal clock witnesses for the three previous residual controls. -/
theorem control_meetings :
    (shortcutStep^[0]) 244 = (shortcutStep^[73]) (9*244-1) ∧
      (shortcutStep^[42]) 235 = (shortcutStep^[15]) (9*235-1) ∧
      (shortcutStep^[4]) 82 = (shortcutStep^[23]) (9*82-1) := by
  decide +kernel

/-- In each original unfunded row, the independent guard removes a concrete
parent retained by the equal-clock guard. -/
theorem strict_guard_witnesses :
    (∃ k j n : ℕ, n % 2 = 1 ∧ 56 + 72*k = 2^j*n ∧ ¬(j = 20 ∨ 22 ≤ j) ∧
      ¬ Merged (244 + 288*k) ∧ Meet (244 + 288*k)) ∧
    (∃ i a n : ℕ, n % 2 = 1 ∧ 272 + 432*i = 2^a*n ∧ ¬(a = 37 ∨ a = 39 ∨ 41 ≤ a) ∧
      ¬ Merged (91 + 144*i) ∧ Meet (91 + 144*i)) ∧
    (∃ k a n : ℕ, n % 2 = 1 ∧ 46 + 162*k = 2^a*n ∧ ¬(a = 38 ∨ a = 40 ∨ 42 ≤ a) ∧
      ¬ Merged (82 + 288*k) ∧ Meet (82 + 288*k)) :=
  ⟨⟨0, 3, 7, by decide, by decide, by decide, controls.1, 0, 73, control_meetings.1⟩,
    ⟨1, 6, 11, by decide, by decide, by decide, controls.2.1, 42, 15, control_meetings.2.1⟩,
    ⟨0, 1, 23, by decide, by decide, by decide, controls.2.2, 4, 23, control_meetings.2.2⟩⟩

#print axioms equal_clock_iff_independent
#print axioms collatz_iff_residual
#print axioms control_meetings
#print axioms strict_guard_witnesses

end CollatzConjecture.ThreeIndependentResidual
