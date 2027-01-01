import Mathlib

/-!
# Layer-cake identity for complete-block counts

For a finite population `s` of rows with complete-block counts `m n`, the total
block count `A* = ∑ m n` equals `∑_{i ≥ 1} Z(i)`, where `Z(i)` counts rows with at
least `i` complete blocks.  With the two linear comparisons between the block
energy `P` and `A*` (a lower row bound `c₁ A* ≤ P + E` and an upper bound
`P ≤ c₂ A*`), a bound `P ≤ X` and a bound `A* ≤ Y` transfer both ways with
explicit constants.

This formalizes items (1) and (3) of note n-dcc564dcdc (part m-a187341ec80b):
`P_k ≤ C Q log k ⇔ ∑_{i≥1} Z_k(i) = O(Q log k)`, and the one-way implication to a
single threshold count `Z_k(i₀)` (Markov).  The constants of the note are
`c₁ = 28`, `c₂ = 3968`.
-/

namespace CollatzConjecture.LayerCakeBlockCount

open Finset

variable {α : Type*}

/-- `Z s m i`: rows of `s` with at least `i` complete blocks. -/
def Z (s : Finset α) (m : α → ℕ) (i : ℕ) : ℕ := (s.filter (fun n => i ≤ m n)).card

/-- Layer cake: if every row has at most `N` blocks then
`∑ m = ∑_{i=1}^{N} Z(i)`. -/
theorem sum_eq_sum_Z (s : Finset α) (m : α → ℕ) (N : ℕ) (hN : ∀ n ∈ s, m n ≤ N) :
    ∑ n ∈ s, m n = ∑ i ∈ Finset.range N, Z s m (i + 1) := by
  classical
  unfold Z
  simp only [card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hmn := hN n hn
  have : (Finset.range N).filter (fun i => i + 1 ≤ m n) = Finset.range (m n) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [← card_filter, this, card_range]

/-- `Z` is antitone in the threshold. -/
theorem Z_antitone (s : Finset α) (m : α → ℕ) : Antitone (Z s m) := by
  intro i j hij
  unfold Z
  exact card_le_card (filter_subset_filter_of_imp (fun n h => le_trans hij h))
  where
    filter_subset_filter_of_imp {p q : α → Prop} [DecidablePred p] [DecidablePred q]
        (h : ∀ n, q n → p n) : s.filter q ⊆ s.filter p := by
      intro n hn
      simp only [mem_filter] at hn ⊢
      exact ⟨hn.1, h n hn.2⟩

/-- Markov: `i₀ · Z(i₀) ≤ ∑ m`. -/
theorem mul_Z_le_sum (s : Finset α) (m : α → ℕ) (i₀ : ℕ) :
    i₀ * Z s m i₀ ≤ ∑ n ∈ s, m n := by
  classical
  unfold Z
  calc i₀ * (s.filter (fun n => i₀ ≤ m n)).card
      = ∑ _n ∈ s.filter (fun n => i₀ ≤ m n), i₀ := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ n ∈ s.filter (fun n => i₀ ≤ m n), m n :=
        sum_le_sum (fun n hn => (mem_filter.mp hn).2)
    _ ≤ ∑ n ∈ s, m n := sum_le_sum_of_subset (filter_subset _ _)

/-- Energy to block count: from the lower row comparison `c₁ A ≤ P + E`,
a bound `P ≤ X` gives `c₁ A ≤ X + E`. -/
theorem blocks_le_of_energy_le {c₁ A P E X : ℝ} (hlow : c₁ * A ≤ P + E) (hP : P ≤ X) :
    c₁ * A ≤ X + E := by linarith

/-- Block count to energy: from the upper comparison `P ≤ c₂ A`,
a bound `A ≤ Y` gives `P ≤ c₂ Y`. -/
theorem energy_le_of_blocks_le {c₂ A P Y : ℝ} (hc₂ : 0 ≤ c₂) (hup : P ≤ c₂ * A)
    (hA : A ≤ Y) : P ≤ c₂ * Y := by nlinarith

/-- Two-sided transfer between the energy `P` and the block count `A`, given
`c₁ A ≤ P + E` and `P ≤ c₂ A` (`c₁ > 0`, `c₂ ≥ 0`). -/
theorem energy_blocks_two_sided {c₁ c₂ A P E : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂)
    (hlow : c₁ * A ≤ P + E) (hup : P ≤ c₂ * A) :
    (∀ X, P ≤ X → A ≤ (X + E) / c₁) ∧ (∀ Y, A ≤ Y → P ≤ c₂ * Y) := by
  refine ⟨fun X hX => ?_, fun Y hY => energy_le_of_blocks_le hc₂ hup hY⟩
  rw [le_div_iff₀ hc₁]
  linarith

/-- The threshold consequence used for `Z_k`: from the energy bound and
`c₁ ∑ m ≤ P + E`, each threshold count satisfies `c₁ i₀ Z(i₀) ≤ X + E`. -/
theorem Z_le_of_energy_le (s : Finset α) (m : α → ℕ) {c₁ P E X : ℝ} (hc₁ : 0 ≤ c₁)
    (hlow : c₁ * (∑ n ∈ s, m n : ℕ) ≤ P + E) (hP : P ≤ X) (i₀ : ℕ) :
    c₁ * (i₀ * Z s m i₀ : ℕ) ≤ X + E := by
  have h := mul_Z_le_sum s m i₀
  have h' : ((i₀ * Z s m i₀ : ℕ) : ℝ) ≤ ((∑ n ∈ s, m n : ℕ) : ℝ) := by exact_mod_cast h
  nlinarith

end CollatzConjecture.LayerCakeBlockCount
