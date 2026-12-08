import Collatz.Ledger.BasinDensityBridge

/-!
# Positive predecessor counts below a strict cutoff

The count contract here matches the public theorem interface in Lech Mazur's
*Positive Lower Density of Collatz Predecessors*. The count theorem itself
enters as an explicit hypothesis.
-/

namespace CollatzConjecture

/-- The number of positive predecessors strictly below `X`. -/
noncomputable def predecessorCountBelow (a X : ℕ) : ℕ :=
  @Nat.count (fun n => 0 < n ∧ reachesTarget a n)
    (fun n => Classical.propDecidable (0 < n ∧ reachesTarget a n)) X

/-- The positive lower density statement in strict-cutoff count form. -/
def PositiveUnitPredecessorCountBelow : Prop :=
  ∀ a : ℕ, 0 < a → ¬3 ∣ a →
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      c * (X : ℝ) ≤ (predecessorCountBelow a X : ℝ)

/-- Shifting the cutoff by one gives the count underlying `predecessorFraction`. -/
theorem predecessorCountBelow_succ (a N : ℕ) :
    predecessorCountBelow a (N + 1) =
      (@Finset.filter ℕ (fun n => reachesTarget a (n + 1))
        (fun n => Classical.propDecidable (reachesTarget a (n + 1))) (Finset.range N)).card := by
  classical
  unfold predecessorCountBelow
  rw [Nat.count_eq_card_filter_range]
  apply Finset.card_bij (fun n _ => n - 1)
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
    have heq : n - 1 + 1 = n := by omega
    exact ⟨by omega, by simpa only [heq] using hn.2.2⟩
  · intro n hn m hm heq
    simp only [Finset.mem_filter] at hn hm
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    refine ⟨n + 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega, hn.2⟩

theorem predecessorFraction_eq_countBelow (a N : ℕ) :
    predecessorFraction a N = (predecessorCountBelow a (N + 1) : ℝ) / (N : ℝ) := by
  classical
  simp only [predecessorFraction, positiveStartsFraction, predecessorCountBelow_succ]

/-- The strict-cutoff contract supplies the predecessor hypothesis in the last-exit route. -/
theorem positiveUnitPredecessorMass_of_countBelow
    (h : PositiveUnitPredecessorCountBelow) : PositiveUnitPredecessorMass := by
  intro a ha hthree
  obtain ⟨c, hc, X₀, hcount⟩ := h a ha hthree
  refine ⟨c, hc, max X₀ 1, ?_⟩
  intro N hN
  have hN₀ : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN₀
  have hcountN := hcount (N + 1) (by omega)
  rw [predecessorFraction_eq_countBelow]
  apply (le_div_iff₀ hNpos).2
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ N) hc.le).trans hcountN

/-- The change from strict to inclusive cutoffs preserves positive lower density. -/
theorem positiveUnitPredecessorCountBelow_iff_mass :
    PositiveUnitPredecessorCountBelow ↔ PositiveUnitPredecessorMass := by
  refine ⟨positiveUnitPredecessorMass_of_countBelow, ?_⟩
  intro h a ha hthree
  obtain ⟨δ, hδ, N₀, hmass⟩ := h a ha hthree
  refine ⟨δ / 2, by positivity, max (N₀ + 1) 2, ?_⟩
  intro X hX
  have hX₁ : 1 ≤ X := by omega
  have hX₂ : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 2 ≤ X by omega)
  have hPos : (0 : ℝ) < ((X - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < X - 1 by omega)
  have hm := hmass (X - 1) (by omega)
  rw [predecessorFraction_eq_countBelow, Nat.sub_add_cancel hX₁] at hm
  have hm' := (le_div_iff₀ hPos).1 hm
  rw [Nat.cast_sub hX₁, Nat.cast_one] at hm'
  exact (show δ / 2 * (X : ℝ) ≤ δ * ((X : ℝ) - 1) by
    nlinarith [mul_nonneg hδ.le (show 0 ≤ (X : ℝ) - 2 by linarith)]).trans hm'

#print axioms predecessorCountBelow_succ
#print axioms predecessorFraction_eq_countBelow
#print axioms positiveUnitPredecessorMass_of_countBelow
#print axioms positiveUnitPredecessorCountBelow_iff_mass

end CollatzConjecture
