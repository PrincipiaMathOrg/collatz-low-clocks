import Mathlib

/-!
# Repeated blocks without a bounded exponent alphabet

Only a finite set, permutation offsets, and an average symbol budget are used.
The heavy-symbol counting estimate supplies matching blocks for every exponent
assignment of average at most two; it does not assert a linear-size match or
rule out integral cycle candidates.
-/

namespace CollatzConjecture.MatchingBlocks

open scoped BigOperators

noncomputable def heavySet {ι : Type} [Fintype ι] (a : ι → ℕ) (A : ℕ) : Finset ι :=
  Finset.univ.filter (fun i => A ≤ a i)

theorem heavy_mass_bound {ι : Type} [Fintype ι] (a : ι → ℕ) (A : ℕ) :
    A * (heavySet a A).card ≤ ∑ i, a i := by
  classical
  calc
    A * (heavySet a A).card = ∑ i ∈ heavySet a A, A := by simp [Nat.mul_comm]
    _ ≤ ∑ i ∈ heavySet a A, a i := by
      apply Finset.sum_le_sum
      intro i hi
      exact (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i, a i := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (by intros; exact Nat.zero_le _)

/-- Distinct length-L blocks are either words on an alphabet of size A,
or are charged to one of L offsets of an entry at least A. -/
theorem card_bound_of_injective_blocks {ι : Type} [Fintype ι]
    (a : ι → ℕ) (L A : ℕ) (offset : Fin L → Equiv.Perm ι)
    (hinj : Function.Injective (fun i => fun t : Fin L => a (offset t i))) :
    Fintype.card ι ≤ A ^ L + L * (heavySet a A).card := by
  classical
  let small (i : ι) : Prop := ∀ t : Fin L, a (offset t i) < A
  let pick (i : ι) (h : ¬small i) : Fin L := Classical.choose (not_forall.mp h)
  have hpick (i : ι) (h : ¬small i) : A ≤ a (offset (pick i h) i) :=
    Nat.le_of_not_gt (Classical.choose_spec (not_forall.mp h))
  let code : ι → (Fin L → Fin A) ⊕ (Fin L × ↥(heavySet a A)) := fun i =>
    if h : small i then Sum.inl (fun t => ⟨a (offset t i), h t⟩)
    else Sum.inr (pick i h, ⟨offset (pick i h) i, by
      simp only [heavySet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hpick i h⟩)
  have hcode : Function.Injective code := by
    intro i j he
    by_cases hi : small i
    · by_cases hj : small j
      · simp only [code, dite_eq_left hi, dite_eq_left hj, Sum.inl.injEq] at he
        apply hinj
        funext t
        exact congrArg Fin.val (congrFun he t)
      · simp [code, hi, hj] at he
    · by_cases hj : small j
      · simp [code, hi, hj] at he
      · simp only [code, dite_eq_right hi, dite_eq_right hj, Sum.inr.injEq, Prod.mk.injEq] at he
        obtain ⟨ht, hv⟩ := he
        have hv' := congrArg Subtype.val hv
        dsimp only at hv'
        rw [ht] at hv'
        exact (offset (pick j hj)).injective hv'
  have hc := Fintype.card_le_of_injective code hcode
  simpa using hc

theorem card_bound_of_injective_blocks_of_budget {ι : Type} [Fintype ι]
    (a : ι → ℕ) (L : ℕ) (offset : Fin L → Equiv.Perm ι)
    (hbudget : ∑ i, a i ≤ 2 * Fintype.card ι)
    (hinj : Function.Injective (fun i => fun t : Fin L => a (offset t i))) :
    Fintype.card ι ≤ 2 * (4 * L) ^ L := by
  have hc := card_bound_of_injective_blocks a L (4 * L) offset hinj
  have hm := (heavy_mass_bound a (4 * L)).trans hbudget
  nlinarith

theorem exists_matching_blocks_of_budget {ι : Type} [Fintype ι]
    (a : ι → ℕ) (L : ℕ) (offset : Fin L → Equiv.Perm ι)
    (hbudget : ∑ i, a i ≤ 2 * Fintype.card ι)
    (hlarge : 2 * (4 * L) ^ L < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ ∀ t : Fin L, a (offset t i) = a (offset t j) := by
  classical
  by_contra h
  have hinj : Function.Injective (fun i => fun t : Fin L => a (offset t i)) := by
    intro i j he
    by_contra hne
    exact h ⟨i, j, hne, fun t => congrFun he t⟩
  exact (Nat.not_lt_of_ge (card_bound_of_injective_blocks_of_budget a L offset hbudget hinj)) hlarge

#print axioms heavy_mass_bound
#print axioms card_bound_of_injective_blocks
#print axioms card_bound_of_injective_blocks_of_budget
#print axioms exists_matching_blocks_of_budget

end CollatzConjecture.MatchingBlocks
