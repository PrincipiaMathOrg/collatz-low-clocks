import Collatz.Community.Ledger.FiniteCellReweighting

namespace CollatzConjecture.SmallAtomBalance

open scoped BigOperators

/-- Crossing a threshold overshoots it by at most one atom. -/
theorem threshold_subset {ι : Type*} (w : ι → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∀ (s : Finset ι) (t : ℝ), 0 ≤ t →
      (∀ i ∈ s, 0 ≤ w i ∧ w i ≤ δ) → t ≤ ∑ i ∈ s, w i →
      ∃ A : Finset ι, A ⊆ s ∧ t ≤ ∑ i ∈ A, w i ∧
        (∑ i ∈ A, w i) ≤ t + δ := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro t ht _ htotal
      refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
      · simpa using htotal
      · simp only [Finset.sum_empty] at *
        linarith
  | @insert a s ha ih =>
      intro t ht hw htotal
      have hwa := hw a (Finset.mem_insert_self a s)
      have hws : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ δ :=
        fun i hi => hw i (Finset.mem_insert_of_mem hi)
      by_cases hsmall : t ≤ w a
      · refine ⟨{a}, by simp, ?_, ?_⟩
        · simpa using hsmall
        · simp only [Finset.sum_singleton]
          linarith [hwa.2]
      · have ht' : 0 ≤ t - w a := by linarith
        have htotal' : t - w a ≤ ∑ i ∈ s, w i := by
          rw [Finset.sum_insert ha] at htotal
          linarith
        obtain ⟨A, hAs, hAlow, hAhigh⟩ := ih (t - w a) ht' hws htotal'
        have haA : a ∉ A := fun h => ha (hAs h)
        refine ⟨insert a A, Finset.insert_subset_insert a hAs, ?_, ?_⟩
        · rw [Finset.sum_insert haA]
          linarith
        · rw [Finset.sum_insert haA]
          linarith

/-- A normalized finite family splits into two masses within one atom of half. -/
theorem half_partition {C : Type*} [Fintype C] [DecidableEq C] (m : C → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hm : ∀ a, 0 ≤ m a) (hnorm : ∑ a, m a = 1)
    (hmax : ∀ a, m a ≤ δ) :
    ∃ A : Finset C,
      (1 / 2 : ℝ) ≤ ∑ a ∈ A, m a ∧
      (∑ a ∈ A, m a) ≤ 1 / 2 + δ ∧
      1 / 2 - δ ≤ ∑ a ∈ Aᶜ, m a ∧
      (∑ a ∈ Aᶜ, m a) ≤ 1 / 2 ∧
      (∑ a ∈ A, m a) + (∑ a ∈ Aᶜ, m a) = 1 ∧
      (δ < 1 / 2 → 0 < (∑ a ∈ A, m a) ∧ 0 < (∑ a ∈ Aᶜ, m a)) := by
  classical
  obtain ⟨A, _, hlow, hhigh⟩ :=
    threshold_subset m δ hδ Finset.univ (1 / 2) (by norm_num)
      (fun a _ => ⟨hm a, hmax a⟩) (by rw [hnorm]; norm_num)
  have hsplit : (∑ a ∈ A, m a) + (∑ a ∈ Aᶜ, m a) = 1 := by
    have hdisj : Disjoint A Aᶜ := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact (Finset.mem_compl.mp hb) ha
    rw [← Finset.sum_union hdisj]
    have hcover : A ∪ Aᶜ = Finset.univ := by ext a; simp
    rw [hcover, hnorm]
  refine ⟨A, hlow, hhigh, ?_, ?_, hsplit, ?_⟩
  · linarith
  · linarith
  · intro hsmall
    constructor <;> linarith

section SourceLabels

variable {I C : Type*} [Fintype I] [DecidableEq C]

/-- Actual source mass of a union of label classes. -/
def sourceMass (c : I → C) (w : I → ℝ) (A : Finset C) : ℝ :=
  ∑ i, if c i ∈ A then w i else 0

theorem cellMass_nonneg (c : I → C) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (a : C) :
    0 ≤ FiniteCellReweighting.cellMass c w a := by
  unfold FiniteCellReweighting.cellMass
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact hw i
  · exact le_rfl

/-- Grouping all source weights by label preserves the total mass. -/
theorem sum_cellMass [Fintype C] (c : I → C) (w : I → ℝ) :
    (∑ a, FiniteCellReweighting.cellMass c w a) = ∑ i, w i := by
  simpa using (FiniteCellReweighting.sum_cell_test c w (fun _ => 1)).symm

/-- A label subset corresponds to an actual source subset, without a distribution premise. -/
theorem sourceMass_eq_sum_cells (c : I → C) (w : I → ℝ) (A : Finset C) :
    sourceMass c w A = ∑ a ∈ A, FiniteCellReweighting.cellMass c w a := by
  classical
  unfold sourceMass FiniteCellReweighting.cellMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [eq_comm]

/-- Small source-label atoms supply two nearly balanced, positive source populations. -/
theorem source_half_partition [Fintype C] (c : I → C) (w : I → ℝ) (δ : ℝ)
    (hδ : 0 ≤ δ) (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1)
    (hmax : ∀ a, FiniteCellReweighting.cellMass c w a ≤ δ) :
    ∃ A : Finset C,
      (1 / 2 : ℝ) ≤ sourceMass c w A ∧
      sourceMass c w A ≤ 1 / 2 + δ ∧
      1 / 2 - δ ≤ sourceMass c w Aᶜ ∧
      sourceMass c w Aᶜ ≤ 1 / 2 ∧
      sourceMass c w A + sourceMass c w Aᶜ = 1 ∧
      (δ < 1 / 2 → 0 < sourceMass c w A ∧ 0 < sourceMass c w Aᶜ) := by
  have hc : ∑ a, FiniteCellReweighting.cellMass c w a = 1 := by
    rw [sum_cellMass c w, hnorm]
  obtain ⟨A, hA⟩ := half_partition (FiniteCellReweighting.cellMass c w) δ hδ
    (cellMass_nonneg c w hw) hc hmax
  refine ⟨A, ?_⟩
  simpa only [sourceMass_eq_sum_cells] using hA

end SourceLabels

#print axioms threshold_subset
#print axioms half_partition
#print axioms cellMass_nonneg
#print axioms sum_cellMass
#print axioms sourceMass_eq_sum_cells
#print axioms source_half_partition

end CollatzConjecture.SmallAtomBalance
