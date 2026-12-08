import Collatz.Ledger.RawExitAncestorCount

/-! # Finite target occupation and all-clock odd ancestry -/

namespace CollatzConjecture

open Finset
open scoped Classical

/-- The number of distinct targets in `S` visited by the orbit from `n`. -/
noncomputable def orbitTargetOccupancy (S : Finset ℕ) (n : ℕ) : ℕ :=
  (S.filter (fun z => reachesTarget z n)).card

private noncomputable def reachIndicator (p : Prop) : ℝ := if p then 1 else 0

private theorem positiveStartsFraction_eq_sum_reachIndicator (P : ℕ → Prop) (X : ℕ) :
    positiveStartsFraction P X = (∑ i ∈ range X, reachIndicator (P (i + 1))) / X := by
  simp [positiveStartsFraction, reachIndicator]

/-- Summing all-clock raw odd ancestry equals the mean of distinct target occupation. -/
theorem sum_oddPredecessorFraction_eq_orbitTargetOccupancy (S : Finset ℕ) (X : ℕ) :
    (∑ z ∈ S, oddPredecessorFraction z X) =
      (∑ i ∈ (range X).filter (fun i => Odd (i + 1)),
        (orbitTargetOccupancy S (i + 1) : ℝ)) / X := by
  simp only [oddPredecessorFraction, positiveStartsFraction_eq_sum_reachIndicator, ← sum_div]
  congr 1
  rw [sum_comm, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : Odd (i + 1)
  · simp [reachIndicator, h, orbitTargetOccupancy]
  · simp [reachIndicator, h]

/-- A per-orbit occupation upper bounds the total ancestry in the target set. -/
theorem sum_oddPredecessorFraction_le_of_orbitTargetOccupancy_le
    (S : Finset ℕ) (X : ℕ) (B : ℝ)
    (h : ∀ n, 0 < n → n ≤ X → Odd n → (orbitTargetOccupancy S n : ℝ) ≤ B) :
    (∑ z ∈ S, oddPredecessorFraction z X) ≤ positiveStartsFraction Odd X * B := by
  rw [sum_oddPredecessorFraction_eq_orbitTargetOccupancy]
  let I := (range X).filter (fun i => Odd (i + 1))
  have hI : I = @Finset.filter ℕ (fun i => Odd (i + 1))
      (fun i => Classical.propDecidable (Odd (i + 1))) (range X) := by
    ext i
    simp [I]
  have hs : (∑ i ∈ I, (orbitTargetOccupancy S (i + 1) : ℝ)) ≤ (I.card : ℝ) * B := by
    calc
      _ ≤ ∑ i ∈ I, B := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hiX, hodd⟩ := mem_filter.mp hi
        exact h (i + 1) (by omega) (by simpa using mem_range.mp hiX) hodd
      _ = _ := by simp
  calc
    _ ≤ ((I.card : ℝ) * B) / X := div_le_div_of_nonneg_right hs (by positivity)
    _ = _ := by
      rw [hI]
      unfold positiveStartsFraction
      ring

/-- The total ancestry bound controls the number of heavy targets. -/
theorem heavy_oddPredecessorFraction_card_mul_le_of_orbitTargetOccupancy_le
    (S : Finset ℕ) (X : ℕ) (B δ : ℝ)
    (h : ∀ n, 0 < n → n ≤ X → Odd n → (orbitTargetOccupancy S n : ℝ) ≤ B) :
    ((S.filter (fun z => δ ≤ oddPredecessorFraction z X)).card : ℝ) * δ ≤
      positiveStartsFraction Odd X * B := by
  let H := S.filter (fun z => δ ≤ oddPredecessorFraction z X)
  calc
    _ = ∑ z ∈ H, δ := by simp [H]
    _ ≤ ∑ z ∈ H, oddPredecessorFraction z X :=
      sum_le_sum (fun _ hz => (mem_filter.mp hz).2)
    _ ≤ ∑ z ∈ S, oddPredecessorFraction z X := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro z _ _
      unfold oddPredecessorFraction positiveStartsFraction
      positivity
    _ ≤ _ := sum_oddPredecessorFraction_le_of_orbitTargetOccupancy_le S X B h

#print axioms sum_oddPredecessorFraction_eq_orbitTargetOccupancy
#print axioms sum_oddPredecessorFraction_le_of_orbitTargetOccupancy_le
#print axioms heavy_oddPredecessorFraction_card_mul_le_of_orbitTargetOccupancy_le

end CollatzConjecture
