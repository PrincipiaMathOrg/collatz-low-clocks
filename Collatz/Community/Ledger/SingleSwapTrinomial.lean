import Mathlib

/-!
# Single-swap trinomial identity (algebraic core of norm-floor §1)

Notation of norm-floor.md / christoffel.md. A cycle word with exponents `e₀ … e_{K-1}`
has path `t_n = Σ_{j<n} e_j` and normalized vertex heights `δ_n = K t_n − n S`.
The path polynomial is `Q_δ(X) = Σ_i X^{δ_i}` (mali's polynomial, normalized so that
its least exponent is 0). For the Christoffel word the `δ_i` are a permutation of
`{0, …, K−1}`.

* `word_swap_ne`, `word_swap_eq`: swapping the adjacent exponents `e_i, e_{i+1}` moves only
  the vertex `t_{i+1}`, by `k = e_{i+1} − e_i` (so `δ_{i+1}` moves by `K·k`).
* `plus_swap` (k = +1): if `δ` is a permutation of `range K` and `δ'` raises `δ_a = r` by `K`,
  then `(X − 1)·Q_{δ'} = (X^K − 1)·(1 − X^r + X^{r+1})` in `ℤ[X]`.
* `minus_swap` (k = −1, renormalized by `X^s`, `s = K − r`):
  `(X − 1)·Q_{δ'} = (X^K − 1)·(X^s − X + 1)`.
* `plus_swap_eval`, `minus_swap_eval`: at any `λ` with `λ^K = 2` (e.g. `λ = 2^{1/K}`),
  `(λ − 1)·Q' (λ) = 1 − λ^r + λ^{r+1}`, resp. `λ^s − λ + 1`.

Numerically confirmed first on all 4858 internal swaps of Christoffel words,
`2 ≤ K < 30`, `K < S < 3K`, `gcd(S,K) = 1` (scripts/lean-16/chk.py).
-/

namespace CollatzConjecture.Ceiling.SingleSwapTrinomial

open Polynomial Finset

/-! ## Word level: a swap moves one vertex -/

/-- Partial sums `t_n = Σ_{j<n} e_j`. -/
def path (e : ℕ → ℤ) (n : ℕ) : ℤ := ∑ j ∈ range n, e j

/-- The word with `e_i, e_{i+1}` swapped. -/
def swapAt (e : ℕ → ℤ) (i : ℕ) : ℕ → ℤ := fun j => e (Equiv.swap i (i + 1) j)

theorem word_swap_ne (e : ℕ → ℤ) (i n : ℕ) (hn : n ≠ i + 1) :
    path (swapAt e i) n = path e n := by
  unfold path swapAt
  rcases le_or_gt n i with h | h
  · refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.1 hj
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  · have h2 : i + 2 ≤ n := by omega
    refine Equiv.Perm.sum_comp (Equiv.swap i (i + 1)) (range n) e ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    have := Equiv.swap_apply_of_ne_of_ne (a := i) (b := i + 1) (x := x)
    simp only [coe_range, Set.mem_Iio]
    by_contra hc
    exact hx (this (by omega) (by omega))

theorem word_swap_eq (e : ℕ → ℤ) (i : ℕ) :
    path (swapAt e i) (i + 1) = path e (i + 1) + (e (i + 1) - e i) := by
  unfold path swapAt
  rw [sum_range_succ, sum_range_succ, Equiv.swap_apply_left]
  have : ∑ j ∈ range i, e (Equiv.swap i (i + 1) j) = ∑ j ∈ range i, e j :=
    sum_congr rfl fun j hj => by
      have hj := mem_range.1 hj
      rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  rw [this]; ring

/-- Heights `δ_n = K t_n − n S`: a swap changes only `δ_{i+1}`, by `K (e_{i+1} − e_i)`. -/
theorem height_swap (e : ℕ → ℤ) (K S : ℤ) (i n : ℕ) :
    K * path (swapAt e i) n - n * S =
      K * path e n - n * S + (if n = i + 1 then K * (e (i + 1) - e i) else 0) := by
  split_ifs with h
  · subst h; rw [word_swap_eq]; ring
  · rw [word_swap_ne e i n h]; ring

/-! ## Polynomial level -/

/-- The path polynomial `Σ_i X^{δ_i}`. -/
noncomputable def pathPoly {K : ℕ} (δ : Fin K → ℕ) : ℤ[X] := ∑ i, X ^ (δ i)

/-- If `δ` is a permutation of `{0,…,K−1}` then `Q_δ = 1 + X + ⋯ + X^{K−1}`. -/
theorem pathPoly_of_perm {K : ℕ} (δ : Fin K → ℕ) (hlt : ∀ i, δ i < K)
    (hinj : Function.Injective δ) : pathPoly δ = ∑ j ∈ range K, (X : ℤ[X]) ^ j := by
  have himg : (univ : Finset (Fin K)).image δ = range K := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exact mem_range.2 (hlt i)
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin, card_range]
  rw [← himg, sum_image (fun x _ y _ h => hinj h)]
  rfl

theorem mul_pathPoly_of_perm {K : ℕ} (δ : Fin K → ℕ) (hlt : ∀ i, δ i < K)
    (hinj : Function.Injective δ) : (X - 1) * pathPoly δ = X ^ K - 1 := by
  rw [pathPoly_of_perm δ hlt hinj, mul_geom_sum]

theorem pathPoly_update {K : ℕ} (δ : Fin K → ℕ) (a : Fin K) (v : ℕ) :
    pathPoly (Function.update δ a v) = pathPoly δ + X ^ v - X ^ (δ a) := by
  unfold pathPoly
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ _ (mem_univ a),
    Function.update_self]
  have : ∑ x ∈ univ.erase a, (X : ℤ[X]) ^ (Function.update δ a v x) =
      ∑ x ∈ univ.erase a, X ^ (δ x) :=
    sum_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]
  rw [this]; ring

theorem pathPoly_shift {K : ℕ} (δ : Fin K → ℕ) (s : ℕ) :
    pathPoly (fun i => δ i + s) = X ^ s * pathPoly δ := by
  unfold pathPoly
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [pow_add, mul_comm]

/-- **Plus swap** (`k = +1`, norm-floor §1): raising one height `r = δ_a` of a permutation
by `K` gives `(X − 1)·Q' = (X^K − 1)·(1 − X^r + X^{r+1})`. -/
theorem plus_swap {K : ℕ} (δ : Fin K → ℕ) (hlt : ∀ i, δ i < K)
    (hinj : Function.Injective δ) (a : Fin K) :
    (X - 1) * pathPoly (Function.update δ a (δ a + K)) =
      (X ^ K - 1) * (1 - X ^ (δ a) + X ^ (δ a + 1)) := by
  rw [pathPoly_update]
  linear_combination mul_pathPoly_of_perm δ hlt hinj

/-- The renormalized minus-swap heights: the vertex `a` drops to height `0`
(it was `δ_a − K`), all others are shifted up by `s = K − δ_a`. -/
def minusHeights {K : ℕ} (δ : Fin K → ℕ) (a : Fin K) (s : ℕ) : Fin K → ℕ :=
  Function.update (fun i => δ i + s) a 0

/-- **Minus swap** (`k = −1`, norm-floor §1): `(X − 1)·Q' = (X^K − 1)·(X^s − X + 1)`
with `s = K − δ_a`. -/
theorem minus_swap {K : ℕ} (δ : Fin K → ℕ) (hlt : ∀ i, δ i < K)
    (hinj : Function.Injective δ) (a : Fin K) (s : ℕ) (hs : δ a + s = K) :
    (X - 1) * pathPoly (minusHeights δ a s) = (X ^ K - 1) * (X ^ s - X + 1) := by
  unfold minusHeights
  rw [pathPoly_update, pathPoly_shift]
  simp only [hs, pow_zero]
  linear_combination (X : ℤ[X]) ^ s * mul_pathPoly_of_perm δ hlt hinj

/-! ## Evaluation at `λ` with `λ^K = 2` -/

theorem plus_swap_eval {A : Type*} [CommRing A] {K : ℕ} (δ : Fin K → ℕ)
    (hlt : ∀ i, δ i < K) (hinj : Function.Injective δ) (a : Fin K) (l : A)
    (hl : l ^ K = 2) :
    (l - 1) * aeval l (pathPoly (Function.update δ a (δ a + K))) =
      1 - l ^ (δ a) + l ^ (δ a + 1) := by
  have h := congrArg (aeval l) (plus_swap δ hlt hinj a)
  simp only [map_mul, map_sub, map_add, map_pow, aeval_X, map_one, hl] at h
  rw [h]; ring

theorem minus_swap_eval {A : Type*} [CommRing A] {K : ℕ} (δ : Fin K → ℕ)
    (hlt : ∀ i, δ i < K) (hinj : Function.Injective δ) (a : Fin K) (s : ℕ)
    (hs : δ a + s = K) (l : A) (hl : l ^ K = 2) :
    (l - 1) * aeval l (pathPoly (minusHeights δ a s)) = l ^ s - l + 1 := by
  have h := congrArg (aeval l) (minus_swap δ hlt hinj a s hs)
  simp only [map_mul, map_sub, map_add, map_pow, aeval_X, map_one, hl] at h
  rw [h]; ring

end CollatzConjecture.Ceiling.SingleSwapTrinomial
