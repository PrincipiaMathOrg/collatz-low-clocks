import Collatz.Community.Ledger.Row314BoardPrefixRepresentatives
import Collatz.Community.Ledger.HeightOneJacobiChargeSeries

namespace CollatzConjecture.Row314BoardPrefixCoefficients

open Row314BoardPrefixRepresentatives
open Row314BoardOriginalRemaining (Required Family)
open HeightOneJacobiChargeSeries (atCharge observed)

def marked (b : ℕ) : Prop :=
  observed (PowerSeries.coeff b (atCharge 1923211028885266)) (2^34 * 3^11)

def shield (b : ℕ) : Prop :=
  observed (PowerSeries.coeff b (atCharge 165393231634)) (2^25 * 3^8)

theorem marked_iff (j : ℕ) : marked (buyer j) ↔ ∃ t, j = markedIndex t := by
  unfold marked
  rw [HeightOneJacobiChargeSeries.observed_iff, HeightOneBuyerCoefficient.selected_iff]
  change (∃ t : ℕ, 204762898 + 301989888*j = 1923211028885266 + 3043362286338048*t) ↔ _
  unfold markedIndex
  constructor <;> rintro ⟨t,h⟩ <;> exact ⟨t,by omega⟩

theorem shield_iff (j : ℕ) : shield (buyer j) ↔ ∃ t, j = shieldIndex t := by
  unfold shield
  rw [HeightOneJacobiChargeSeries.observed_iff, HeightOneBuyerCoefficient.selected_iff]
  change (∃ t : ℕ, 204762898 + 301989888*j = 165393231634 + 220150628352*t) ↔ _
  unfold shieldIndex
  constructor <;> rintro ⟨t,h⟩ <;> exact ⟨t,by omega⟩

theorem separated (j : ℕ) (m : marked (buyer j)) : ¬shield (buyer j) := by
  obtain ⟨s,rfl⟩ := (marked_iff j).mp m
  intro h
  obtain ⟨t,e⟩ := (shield_iff _).mp h
  exact disjoint s t e

/-- The coefficients are read at the original physical degree. All other inputs
in this prefix are discharged unconditionally at the original guarded interface. -/
theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314CrossedFloorBatchCriterion.Remaining P ↔
      (∀ i : Fin 34, i.val < 19 → i.val ≠ 15 → Family P i) ∧
      ∀ j, (marked (buyer j) ∨ shield (buyer j)) → Required P (input j) := by
  rw [Row314BoardPrefixRepresentatives.remaining_iff inv]
  constructor
  · rintro ⟨early,m,g⟩
    refine ⟨early,fun j h => ?_⟩
    rcases h with hm | hg
    · obtain ⟨s,rfl⟩ := (marked_iff _).mp hm
      exact m s
    · obtain ⟨t,rfl⟩ := (shield_iff _).mp hg
      exact g t
  · rintro ⟨early,read⟩
    exact ⟨early, fun s => read _ (Or.inl ((marked_iff _).mpr ⟨s,rfl⟩)),
      fun t => read _ (Or.inr ((shield_iff _).mpr ⟨t,rfl⟩))⟩

#print axioms marked_iff
#print axioms shield_iff
#print axioms remaining_iff
end CollatzConjecture.Row314BoardPrefixCoefficients
