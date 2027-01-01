import Mathlib

/- Inverse-tree pruning, staged abstract core
(part lean-c01f17b8d452).

The six unordered exponent pairs at a node are
{2,4}, {1,3}, {2,6}, {3,5}, {4,6}, {1,5}: the cheaper choice
has exponent at most 4 and the costlier at most 6.  Hence a
depth-h word with k costlier letters has total exponent at most
4h + 2k, so at most 5h when 2k <= h, and then
3^h * y <= 2^(total) * b implies 3^h * y <= 32^h * b.
Complementation pairs words: for every word, it or its complement
has at most half costlier letters, giving a pruned representative
with total exponent at most 5h.

NOT established here: the WalletInverseOddGrowth /
WalletOrbitBlockEmbedding instantiation, distinctness of the
2^(h-1) pruned endpoints, the WalletCountedOrbitBlocks.count
statement in window-start progressions, and any transfer to
noDivergentOrbit / noNontrivialCycle.  Collatz is not proved. -/

namespace CollatzConjecture.InverseTreePruningCore

open Finset

/-- The six unordered exponent pairs, cheaper first. -/
def pairs : List (ℕ × ℕ) := [(2, 4), (1, 3), (2, 6), (3, 5), (4, 6), (1, 5)]

theorem pair_bounds : ∀ p ∈ pairs, p.1 ≤ 4 ∧ p.2 ≤ 6 ∧ p.1 < p.2 := by
  decide

/-- Number of costlier letters in a word. -/
def costlierCount {h : ℕ} (b : Fin h → Bool) : ℕ :=
  (univ.filter (fun i => b i = true)).card

theorem costlierCount_complement {h : ℕ} (b : Fin h → Bool) :
    costlierCount b + costlierCount (fun i => !b i) = h := by
  classical
  unfold costlierCount
  have h1 : (univ.filter (fun i => (!b i) = true))
      = univ.filter (fun i => ¬ b i = true) := by
    ext i
    simp [Bool.not_eq_true]
  rw [h1]
  have h2 := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin h))) (p := fun i => b i = true)
  simpa using h2

/-- One side of each complementary pair is pruned: at most half
its letters are costlier. -/
theorem exists_pruned_side {h : ℕ} (b : Fin h → Bool) :
    2 * costlierCount b ≤ h ∨
      2 * costlierCount (fun i => !b i) ≤ h := by
  have hsum := costlierCount_complement b
  omega

/-- Total exponent of a word: cheaper exponent `lo i` or costlier
exponent `hi i` at each node. -/
def totalExponent {h : ℕ} (b : Fin h → Bool) (lo hi : Fin h → ℕ) : ℕ :=
  ∑ i, (if b i = true then hi i else lo i)

theorem totalExponent_le {h : ℕ} (b : Fin h → Bool) (lo hi : Fin h → ℕ)
    (hlo : ∀ i, lo i ≤ 4) (hhi : ∀ i, hi i ≤ 6) :
    totalExponent b lo hi ≤ 4 * h + 2 * costlierCount b := by
  unfold totalExponent costlierCount
  have hle : ∀ i ∈ (univ : Finset (Fin h)),
      (if b i = true then hi i else lo i)
        ≤ 4 + (if b i = true then 2 else 0) := by
    intro i _
    have h1 := hlo i
    have h2 := hhi i
    by_cases hb : b i = true <;> simp [hb] <;> omega
  calc ∑ i, (if b i = true then hi i else lo i)
      ≤ ∑ i, (4 + (if b i = true then 2 else 0)) :=
        Finset.sum_le_sum hle
    _ = 4 * h + 2 * (univ.filter (fun i => b i = true)).card := by
        rw [Finset.sum_add_distrib]
        have hsum : (∑ i, (if b i = true then 2 else 0))
            = 2 * (univ.filter (fun i => b i = true)).card := by
          rw [← Finset.sum_filter]
          simp [Finset.sum_const, mul_comm]
        rw [hsum]
        simp [Finset.sum_const, Finset.card_univ, mul_comm]

/-- A pruned word (at most half costlier letters) has total
exponent at most `5h`. -/
theorem totalExponent_le_five_mul {h : ℕ} (b : Fin h → Bool)
    (lo hi : Fin h → ℕ) (hlo : ∀ i, lo i ≤ 4) (hhi : ∀ i, hi i ≤ 6)
    (hpruned : 2 * costlierCount b ≤ h) :
    totalExponent b lo hi ≤ 5 * h := by
  have := totalExponent_le b lo hi hlo hhi
  omega

/-- Every word has a pruned representative (itself or its
complement) whose total exponent is at most `5h`. -/
theorem exists_pruned_representative {h : ℕ} (b : Fin h → Bool)
    (lo hi : Fin h → ℕ) (hlo : ∀ i, lo i ≤ 4) (hhi : ∀ i, hi i ≤ 6) :
    ∃ c : Fin h → Bool, (c = b ∨ c = fun i => !b i) ∧
      2 * costlierCount c ≤ h ∧ totalExponent c lo hi ≤ 5 * h := by
  rcases exists_pruned_side b with hb | hb
  · exact ⟨b, Or.inl rfl, hb,
      totalExponent_le_five_mul b lo hi hlo hhi hb⟩
  · exact ⟨fun i => !b i, Or.inr rfl, hb,
      totalExponent_le_five_mul _ lo hi hlo hhi hb⟩

/-- Endpoint form: total exponent at most `5h` turns
`3^h * y <= 2^(total) * b` into `3^h * y <= 32^h * b`. -/
theorem endpoint_bound {h total y b : ℕ} (htotal : total ≤ 5 * h)
    (hbound : 3 ^ h * y ≤ 2 ^ total * b) :
    3 ^ h * y ≤ 32 ^ h * b := by
  have hpow : (2 : ℕ) ^ total ≤ 32 ^ h := by
    calc (2 : ℕ) ^ total ≤ 2 ^ (5 * h) :=
          Nat.pow_le_pow_right (by norm_num) htotal
      _ = 32 ^ h := by rw [pow_mul]; norm_num
  exact le_trans hbound (Nat.mul_le_mul_right b hpow)

end CollatzConjecture.InverseTreePruningCore
