import Mathlib

/-!
Multiplicity window / sibling decomposition / evasion conditional core
(part lean-4cfa43d6be5a).

Exact finite interface: weights in a window with a per-point upper bound
have total at most `window size * upper`; a partition into sibling blocks
decomposes the total; a large total against a per-point upper bound
forces many points (multiplicity lower bound); and if an "evasive"
configuration is defined by exceeding a cap that the sibling upper bounds
already respect, no evasive configuration exists. The concrete
`r ≤ 1.189` certificate, the window `log M` bound, and identification of
evasive configurations with Collatz data are explicit hypotheses, not
proved here. Conditional interface only.
-/

namespace CollatzConjecture.MultiplicityWindow

open Finset

/-- Window bound: per-point upper bound times window size. -/
theorem sum_le_card_mul_of_forall_le {α : Type*} (s : Finset α) (f : α → ℕ)
    (U : ℕ) (h : ∀ x ∈ s, f x ≤ U) :
    ∑ x ∈ s, f x ≤ s.card * U := by
  calc ∑ x ∈ s, f x ≤ ∑ _x ∈ s, U := Finset.sum_le_sum h
    _ = s.card * U := by rw [Finset.sum_const, smul_eq_mul]

/-- Sibling decomposition: total over a disjoint union of blocks is the
sum of block totals. -/
theorem sum_biUnion_blocks {α ι : Type*} [DecidableEq α] (blocks : Finset ι)
    (block : ι → Finset α) (f : α → ℕ)
    (hdisj : (blocks : Set ι).PairwiseDisjoint block) :
    ∑ x ∈ blocks.biUnion block, f x
      = ∑ i ∈ blocks, ∑ x ∈ block i, f x :=
  Finset.sum_biUnion hdisj

/-- Sibling upper bound: if each block total is at most `cap i`, the
whole total is at most the sum of caps. -/
theorem sum_biUnion_le_of_block_le {α ι : Type*} [DecidableEq α]
    (blocks : Finset ι) (block : ι → Finset α) (f : α → ℕ) (cap : ι → ℕ)
    (hdisj : (blocks : Set ι).PairwiseDisjoint block)
    (hcap : ∀ i ∈ blocks, ∑ x ∈ block i, f x ≤ cap i) :
    ∑ x ∈ blocks.biUnion block, f x ≤ ∑ i ∈ blocks, cap i := by
  rw [sum_biUnion_blocks blocks block f hdisj]
  exact Finset.sum_le_sum hcap

/-- Multiplicity lower bound: a total of at least `L` with per-point
weight at most `U` forces `L ≤ card * U`; in particular if `U ≥ 1` and
`L > (M - 1) * U` then the window contains at least `M` points. -/
theorem card_ge_of_sum_ge {α : Type*} (s : Finset α) (f : α → ℕ)
    (U L M : ℕ) (hU : ∀ x ∈ s, f x ≤ U) (hL : L ≤ ∑ x ∈ s, f x)
    (hM : (M - 1) * U < L) :
    M ≤ s.card := by
  by_contra hcon
  push Not at hcon
  have hcard : s.card ≤ M - 1 := Nat.le_sub_one_of_lt hcon
  have h1 : ∑ x ∈ s, f x ≤ s.card * U := sum_le_card_mul_of_forall_le s f U hU
  have h2 : s.card * U ≤ (M - 1) * U := Nat.mul_le_mul_right U hcard
  omega

/-- Evasion conditional: if evasive means total weight strictly above
`cap`, and sibling block caps sum to at most `cap`, then the union is
not evasive. -/
theorem not_evasive_of_sibling_caps {α ι : Type*} [DecidableEq α]
    (blocks : Finset ι) (block : ι → Finset α) (f : α → ℕ)
    (cap : ι → ℕ) (Cap : ℕ)
    (hdisj : (blocks : Set ι).PairwiseDisjoint block)
    (hcap : ∀ i ∈ blocks, ∑ x ∈ block i, f x ≤ cap i)
    (hsum : ∑ i ∈ blocks, cap i ≤ Cap) :
    ¬ Cap < ∑ x ∈ blocks.biUnion block, f x := by
  have h := sum_biUnion_le_of_block_le blocks block f cap hdisj hcap
  omega

/-- Window log bound, exact form: if the window has at most `2 ^ k`
points each of weight at most `U`, total weight is at most `2 ^ k * U`.
(The `log M` window size itself is an explicit hypothesis.) -/
theorem sum_le_pow_mul_of_card_le {α : Type*} (s : Finset α) (f : α → ℕ)
    (k U : ℕ) (hcard : s.card ≤ 2 ^ k) (hU : ∀ x ∈ s, f x ≤ U) :
    ∑ x ∈ s, f x ≤ 2 ^ k * U :=
  le_trans (sum_le_card_mul_of_forall_le s f U hU)
    (Nat.mul_le_mul_right U hcard)

end CollatzConjecture.MultiplicityWindow
