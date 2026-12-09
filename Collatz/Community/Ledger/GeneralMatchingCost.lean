import Collatz.Community.Ledger.GeneralMatchingCounting
import Collatz.Ledger.CycleSuffix

/-!
# Cost-coded matching blocks

The total block cost and the exact affine numerator form an injective code for
positive exponent blocks. The average exponent bound two therefore forces a
length-L repeated block once the phase count exceeds 8 * L * 24^L.
The threshold is logarithmic in the period, and gives no linear-size repetition.
-/

namespace CollatzConjecture.MatchingBlocks

open scoped BigOperators

def offsetWord {ι : Type} (a : ι → ℕ) (L : ℕ) (offset : Fin L → Equiv.Perm ι) (i : ι) :
    List ℕ := List.ofFn (fun t : Fin L => a (offset t i))

def blockCost {ι : Type} (a : ι → ℕ) (L : ℕ) (offset : Fin L → Equiv.Perm ι) (i : ι) : ℕ :=
  ∑ t : Fin L, a (offset t i)

theorem sum_blockCost {ι : Type} [Fintype ι] (a : ι → ℕ) (L : ℕ)
    (offset : Fin L → Equiv.Perm ι) :
    ∑ i, blockCost a L offset i = L * ∑ i, a i := by
  classical
  simp only [blockCost]
  rw [Finset.sum_comm]
  calc
    (∑ t : Fin L, ∑ i, a (offset t i)) = ∑ _t : Fin L, ∑ i, a i := by
      apply Finset.sum_congr rfl
      intro t _
      exact Equiv.sum_comp (offset t) a
    _ = _ := by simp

theorem offsetWord_numerator_lt {ι : Type} (a : ι → ℕ) (L : ℕ)
    (offset : Fin L → Equiv.Perm ι) (ha : ∀ i, 0 < a i) (i : ι)
    (hc : blockCost a L offset i < 4 * L) :
    wordNumerator (offsetWord a L offset i) < 24 ^ L := by
  have hpos : ∀ x ∈ offsetWord a L offset i, 0 < x := by
    intro x hx
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx
    exact ha _
  have hlen : (offsetWord a L offset i).length = L := by simp [offsetWord]
  have hsum : (offsetWord a L offset i).sum = blockCost a L offset i := by
    simp [offsetWord, blockCost, List.sum_ofFn]
  have hex : blockCost a L offset i - L ≤ 3 * L := by omega
  have hp : (2 : ℕ) ^ (blockCost a L offset i - L) ≤ 2 ^ (3 * L) :=
    Nat.pow_le_pow_right (by decide) hex
  have hnum := wordNumerator_lt_pow_excess (offsetWord a L offset i) hpos
  rw [hlen, hsum] at hnum
  calc
    _ < 2 ^ (blockCost a L offset i - L) * 3 ^ L := hnum
    _ ≤ 2 ^ (3 * L) * 3 ^ L := Nat.mul_le_mul_right _ hp
    _ = 24 ^ L := by rw [pow_mul, ← mul_pow]; norm_num

theorem card_le_small_code_add_heavy {ι β : Type} [Fintype ι] [Fintype β]
    (cost : ι → ℕ) (C : ℕ) (code : {i // cost i < C} → β)
    (hinj : Function.Injective code) :
    Fintype.card ι ≤ Fintype.card β + (heavySet cost C).card := by
  classical
  let f : ι → β ⊕ ↥(heavySet cost C) := fun i =>
    if h : cost i < C then Sum.inl (code ⟨i, h⟩)
    else Sum.inr ⟨i, by
      simp only [heavySet, Finset.mem_filter, Finset.mem_univ, true_and]
      omega⟩
  have hf : Function.Injective f := by
    intro i j he
    by_cases hi : cost i < C
    · by_cases hj : cost j < C
      · simp only [f, dite_eq_left hi, dite_eq_left hj, Sum.inl.injEq] at he
        exact congrArg Subtype.val (hinj he)
      · simp [f, hi, hj] at he
    · by_cases hj : cost j < C
      · simp [f, hi, hj] at he
      · simp only [f, dite_eq_right hi, dite_eq_right hj, Sum.inr.injEq] at he
        exact congrArg Subtype.val he
  simpa using Fintype.card_le_of_injective f hf

/-- Cost plus exact affine numerator codes all light positive blocks.
This removes any dependence on the largest exponent. -/
theorem card_bound_of_injective_cost_blocks {ι : Type} [Fintype ι]
    (a : ι → ℕ) (L : ℕ) (offset : Fin L → Equiv.Perm ι)
    (ha : ∀ i, 0 < a i)
    (hinj : Function.Injective (fun i => fun t : Fin L => a (offset t i))) :
    Fintype.card ι ≤ 4 * L * 24 ^ L + (heavySet (blockCost a L offset) (4 * L)).card := by
  classical
  let code : {i // blockCost a L offset i < 4 * L} → Fin (4 * L) × Fin (24 ^ L) :=
    fun i => (⟨blockCost a L offset i, i.property⟩,
      ⟨wordNumerator (offsetWord a L offset i), offsetWord_numerator_lt a L offset ha i i.property⟩)
  have hc : Function.Injective code := by
    intro i j he
    have hs : blockCost a L offset i = blockCost a L offset j :=
      congrArg (fun p => (p.1 : Fin (4 * L)).val) he
    have hn : wordNumerator (offsetWord a L offset i) = wordNumerator (offsetWord a L offset j) :=
      congrArg (fun p => (p.2 : Fin (24 ^ L)).val) he
    have hw : offsetWord a L offset i = offsetWord a L offset j :=
      eq_of_wordNumerator_eq (by simp [offsetWord])
        (by simpa [offsetWord, blockCost, List.sum_ofFn] using hs)
        (by intro x hx; obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx; exact ha _)
        (by intro x hx; obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hx; exact ha _) hn
    apply Subtype.ext
    apply hinj
    exact List.ofFn_injective hw
  have hc' := card_le_small_code_add_heavy (blockCost a L offset) (4 * L) code hc
  simpa using hc'

/-- Alphabet-free logarithmic repeated-block threshold. -/
theorem card_bound_of_injective_cost_blocks_of_budget {ι : Type} [Fintype ι]
    (a : ι → ℕ) (L : ℕ) (offset : Fin L → Equiv.Perm ι)
    (hL : 0 < L) (ha : ∀ i, 0 < a i)
    (hbudget : ∑ i, a i ≤ 2 * Fintype.card ι)
    (hinj : Function.Injective (fun i => fun t : Fin L => a (offset t i))) :
    Fintype.card ι ≤ 8 * L * 24 ^ L := by
  have hc := card_bound_of_injective_cost_blocks a L offset ha hinj
  have hm := heavy_mass_bound (blockCost a L offset) (4 * L)
  rw [sum_blockCost] at hm
  have hb := Nat.mul_le_mul_left L hbudget
  have hc' := Nat.mul_le_mul_left (2 * L) hc
  by_contra! h
  have hh := Nat.mul_lt_mul_of_pos_left h hL
  nlinarith

theorem exists_matching_cost_blocks_of_budget {ι : Type} [Fintype ι]
    (a : ι → ℕ) (L : ℕ) (offset : Fin L → Equiv.Perm ι)
    (hL : 0 < L) (ha : ∀ i, 0 < a i)
    (hbudget : ∑ i, a i ≤ 2 * Fintype.card ι)
    (hlarge : 8 * L * 24 ^ L < Fintype.card ι) :
    ∃ i j, i ≠ j ∧ ∀ t : Fin L, a (offset t i) = a (offset t j) := by
  classical
  by_contra h
  have hinj : Function.Injective (fun i => fun t : Fin L => a (offset t i)) := by
    intro i j he
    by_contra hne
    exact h ⟨i, j, hne, fun t => congrFun he t⟩
  exact (Nat.not_lt_of_ge
    (card_bound_of_injective_cost_blocks_of_budget a L offset hL ha hbudget hinj)) hlarge

#print axioms sum_blockCost
#print axioms offsetWord_numerator_lt
#print axioms card_bound_of_injective_cost_blocks
#print axioms card_bound_of_injective_cost_blocks_of_budget
#print axioms exists_matching_cost_blocks_of_budget

end CollatzConjecture.MatchingBlocks
