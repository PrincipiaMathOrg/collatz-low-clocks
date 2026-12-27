import Collatz.Community.Ledger.Row314OwnOneMeetBookA
import Collatz.Community.Ledger.Row314OwnOneMeetBookB
import Collatz.Community.Ledger.Row314OwnOneMeetBookC
import Collatz.Community.Ledger.Row314OwnOneMeetBookD
import Collatz.Community.Ledger.Row314OwnOneMeetBookE

/-!
# Row 314 own height 1: 2700 dyadic cylinders (depth ≤ 16) paid by meet words

Union of the books `Row314OwnOneMeetBook*`. The cylinders are pairwise disjoint and cover the
share 9451/65536 of all `t` (callers `B = 82 + 576 * t`, i.e. `B = 82 + 288 * h` with `h = 2 * t`).

* `Covered t`: `t` lies in one of the listed cylinders (decidable).
* `covered_pays`: `Covered t → TriplingAgreementBelowWith W P (82 + 576 * t) → (P B ↔ P (9B-1))`.
* `even_clause`: the same as the `h` even clause of the row-314 callback.
* `remaining_even`: for even `h` the clause is only needed off the covered cylinders.
* `criterion_off`: global residue agreement at `W` iff `RemainingOff`, the landed criterion
  `ExactGateMeetWord314.criterion_without_55` with the covered cylinders removed.
-/

namespace CollatzConjecture.Row314OwnOneMeetCylinders

open Function TriplingNineStackedThree
open EvenCoverActualParent (W)
open Row314OwnOneMeetCells

/-- `t` lies in one of the listed cylinders. -/
def Covered (t : ℕ) : Prop :=
  CoveredBy Row314OwnOneMeetBookA.cells t ∨
  CoveredBy Row314OwnOneMeetBookB.cells t ∨
  CoveredBy Row314OwnOneMeetBookC.cells t ∨
  CoveredBy Row314OwnOneMeetBookD.cells t ∨
  CoveredBy Row314OwnOneMeetBookE.cells t

instance (t : ℕ) : Decidable (Covered t) := by unfold Covered; infer_instance

/-- Every covered `t`: the caller `82 + 576 * t` is paid at the rank `W`. -/
theorem covered_pays {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {t : ℕ}
    (cov : Covered t) (below : TriplingAgreementBelowWith W P (82 + 576 * t)) :
    P (82 + 576 * t) ↔ P (9 * (82 + 576 * t) - 1) := by
  unfold Covered at cov
  rcases cov with cov | cov | cov | cov | cov
  · exact Row314OwnOneMeetBookA.pays inv cov below
  · exact Row314OwnOneMeetBookB.pays inv cov below
  · exact Row314OwnOneMeetBookC.pays inv cov below
  · exact Row314OwnOneMeetBookD.pays inv cov below
  · exact Row314OwnOneMeetBookE.pays inv cov below

/-- The `h = 2t` clause of the row-314 callback on the covered cylinders. -/
theorem even_clause {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {h : ℕ}
    (even : h % 2 = 0) (cov : Covered (h / 2))
    (below : TriplingAgreementBelowWith W P (82 + 288 * h)) :
    P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1) := by
  have e : 82 + 288 * h = 82 + 576 * (h / 2) := by omega
  rw [e] at below ⊢
  exact covered_pays inv cov below

/-- For even `h` the callback obligation is only needed off the covered cylinders. -/
theorem remaining_even {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (rest : ∀ h, h % 2 = 0 → ¬ Covered (h / 2) →
      TriplingAgreementBelowWith W P (82 + 288 * h) →
      (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1))) :
    ∀ h, h % 2 = 0 → TriplingAgreementBelowWith W P (82 + 288 * h) →
      (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)) := by
  intro h even below
  by_cases cov : Covered (h / 2)
  · exact even_clause inv even cov below
  · exact rest h even cov below

/-- `ExactGateMeetWord314.RemainingWithout55` with the covered cylinders removed from the
row-314 clause. -/
def RemainingOff (P : ℕ → Prop) : Prop :=
  (∀ k, ¬ 2 ^ 19 ∣ 56 + 72 * k → ¬ ExactEvenGateCriterion.accepts (244 + 288 * k) →
    TriplingAgreementBelowWith W P (244 + 288 * k) →
    (P (244 + 288 * k) ↔ P (9 * (244 + 288 * k) - 1))) ∧
  (∀ i, ¬ 2 ^ 23 ∣ 272 + 432 * i → ¬ ExactEvenGateCriterion.accepts (91 + 144 * i) →
    TriplingAgreementBelowWith W P (91 + 144 * i) →
    (P (91 + 144 * i) ↔ P (9 * (91 + 144 * i) - 1))) ∧
  (∀ h, ¬ ((2 ^ 22 ∣ 46 + 162 * h) ∨ (2 ^ 61 ∣ 56 + 216 * h) ∨
      (∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19)) →
    ¬ ExactEvenGateCriterion.accepts (82 + 288 * h) →
    ¬ 2 ^ 55 ∣ (82 + 288 * h + ExactGateLowCylindersOrbit.D314) →
    ¬ (h % 2 = 0 ∧ Covered (h / 2)) →
    TriplingAgreementBelowWith W P (82 + 288 * h) →
    (P (82 + 288 * h) ↔ P (9 * (82 + 288 * h) - 1)))

/-- Global residue agreement at `W` reduces to `RemainingOff`. -/
theorem criterion_off {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n % 9 = 1 → (P n ↔ P (9 * n - 1))) ↔ RemainingOff P := by
  rw [ExactGateMeetWord314.criterion_without_55 inv]
  constructor
  · rintro ⟨h224, h303, h314⟩
    exact ⟨h224, h303, fun h h1 h2 h3 _ => h314 h h1 h2 h3⟩
  · rintro ⟨h224, h303, h314⟩
    refine ⟨h224, h303, fun h h1 h2 h3 below => ?_⟩
    by_cases cov : h % 2 = 0 ∧ Covered (h / 2)
    · exact even_clause inv cov.1 cov.2 below
    · exact h314 h h1 h2 h3 cov below

#print axioms covered_pays
#print axioms even_clause
#print axioms remaining_even
#print axioms criterion_off

end CollatzConjecture.Row314OwnOneMeetCylinders
