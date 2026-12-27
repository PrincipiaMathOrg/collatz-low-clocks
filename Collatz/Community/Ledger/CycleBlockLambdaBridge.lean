import Mathlib
import Collatz.Community.Ledger.CycleTwoBlock
import Collatz.Community.Ledger.CycleBalancedBlock
import Collatz.Community.Ledger.CycleBlockLambdaFixed

/-!
# Closed `r`-block words satisfy the hypotheses of `fixed_r_lambda`

Part lean-08693aac64ae. `CycleBlockLambdaFixed.fixed_r_lambda` is stated for an abstract real
recursion `u (i+1) = 3^(k_i)/2^(s_i) · u i + ε i`. Here it is derived from actual blocks
(`CycleBlockAffine.Path`):

* `block_step`: with `u = y + 1`, `u' = y' + 1`, `y + 1 = 2^(L+1) U`, `y' + 1 = 2^(L'+1) U'`,
  `u' = 3^(L+t) / 2^(L+B) · u + 2 F / 2^B` (from `CycleTwoBlock.block_eq`).
* `eps_nonneg`, `eps_lt_two`: `0 ≤ 2 F / 2^B < 2` (from `F_nonneg`, `F_lt`, drops `≥ 2`).
* `closed_word_lambda`: a closed word of `r` blocks (periodic indexing), drops `≥ 2`, at least
  one drop per block, `U_i ≥ 1` and `y_i + 1 ≥ 8`, satisfies the conclusion of
  `fixed_r_lambda`: `s log 2 - k log 3 < C_r e^{-c_r k}`.
-/

namespace CollatzConjecture.CycleBlockLambdaBridge

open CycleBlockAffine CycleTwoBlock

/-- **One block as the affine step of `fixed_r_lambda`**. -/
theorem block_step (L L' : ℕ) (ds : List ℕ) (y y' U U' : ℤ) (hd : ∀ b ∈ ds, 2 ≤ b)
    (hp : Path (List.replicate L 1 ++ ds) y y')
    (hU : y + 1 = 2 ^ (L + 1) * U) (hU' : y' + 1 = 2 ^ (L' + 1) * U') :
    (y' : ℝ) + 1 = (3 : ℝ) ^ (L + ds.length) / 2 ^ (L + ds.sum) * ((y : ℝ) + 1) +
      2 * (F ds : ℝ) / 2 ^ ds.sum := by
  have hd' : ∀ b ∈ ds, 1 ≤ b := fun b hb => by have := hd b hb; omega
  have h := block_eq L L' ds y y' U U' hd' hp hU hU'
  have hR : (2 : ℝ) ^ (ds.sum + L') * (U' : ℝ) - (3 : ℝ) ^ (L + ds.length) * (U : ℝ) =
      (F ds : ℝ) := by exact_mod_cast h
  have hUr : (y : ℝ) + 1 = 2 ^ (L + 1) * (U : ℝ) := by exact_mod_cast hU
  have hU'r : (y' : ℝ) + 1 = 2 ^ (L' + 1) * (U' : ℝ) := by exact_mod_cast hU'
  rw [hUr, hU'r, ← hR]
  have e1 : (2 : ℝ) ^ (L + ds.sum) = 2 ^ L * 2 ^ ds.sum := pow_add _ _ _
  have e2 : (2 : ℝ) ^ (ds.sum + L') = 2 ^ ds.sum * 2 ^ L' := pow_add _ _ _
  have e3 : (2 : ℝ) ^ (L' + 1) = 2 ^ L' * 2 := pow_succ _ _
  have e4 : (2 : ℝ) ^ (L + 1) = 2 ^ L * 2 := pow_succ _ _
  rw [e1, e2, e3, e4]
  have h1 : (0 : ℝ) < 2 ^ L := by positivity
  have h2 : (0 : ℝ) < 2 ^ ds.sum := by positivity
  field_simp
  ring

theorem eps_nonneg (ds : List ℕ) : 0 ≤ 2 * (F ds : ℝ) / 2 ^ ds.sum := by
  have : (0 : ℝ) ≤ F ds := by exact_mod_cast F_nonneg ds
  positivity

theorem eps_lt_two (ds : List ℕ) (hd : ∀ b ∈ ds, 2 ≤ b) : 2 * (F ds : ℝ) / 2 ^ ds.sum < 2 := by
  have hF : (F ds : ℝ) < 2 ^ ds.sum := by exact_mod_cast F_lt ds hd
  have h2 : (0 : ℝ) < 2 ^ ds.sum := by positivity
  rw [div_lt_iff₀ h2]
  linarith

/-- **Fixed-`r` bound for actual closed words**. -/
theorem closed_word_lambda (r : ℕ) (hr : 0 < r) (L : ℕ → ℕ) (ds : ℕ → List ℕ) (y U : ℕ → ℤ)
    (hd : ∀ i, ∀ b ∈ ds i, 2 ≤ b) (hlen : ∀ i, 1 ≤ (ds i).length)
    (hp : ∀ i, Path (List.replicate (L i) 1 ++ ds i) (y i) (y (i + 1)))
    (hU : ∀ i, y i + 1 = 2 ^ (L i + 1) * U i) (hU1 : ∀ i, 1 ≤ U i) (h8 : ∀ i, 8 ≤ y i + 1)
    (hper : ∀ i, y (i + r) = y i) :
    ((∑ i ∈ Finset.range r, (L i + (ds i).sum) : ℕ) : ℝ) * Real.log 2 -
        ((∑ i ∈ Finset.range r, (L i + (ds i).length) : ℕ) : ℝ) * Real.log 3 <
      8 * r / 3 *
        Real.exp (-(r * Real.log 12 * (Real.log 3 / Real.log 2 - 1) /
          (2 * ((Real.log 3 / Real.log 2) ^ r - 1)))) *
        Real.exp (-(Real.log (4 / 3) / 2 * (Real.log 3 / Real.log 2 - 1) /
          ((Real.log 3 / Real.log 2) ^ r - 1)) *
          ((∑ i ∈ Finset.range r, (L i + (ds i).length) : ℕ) : ℝ)) := by
  refine CycleBlockLambdaFixed.fixed_r_lambda r hr (fun i => (y i : ℝ) + 1)
    (fun i => 2 * (F (ds i) : ℝ) / 2 ^ (ds i).sum) L (fun i => (ds i).length)
    (fun i => (ds i).sum) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    show (8 : ℝ) ≤ (y i : ℝ) + 1
    exact_mod_cast h8 i
  · intro i
    show (2 : ℝ) ^ (L i + 1) ≤ (y i : ℝ) + 1
    have h1 : (1 : ℝ) ≤ U i := by exact_mod_cast hU1 i
    have h2 : (y i : ℝ) + 1 = 2 ^ (L i + 1) * (U i : ℝ) := by exact_mod_cast hU i
    rw [h2]
    have h3 : (0 : ℝ) < 2 ^ (L i + 1) := by positivity
    nlinarith
  · intro i
    exact block_step (L i) (L (i + 1)) (ds i) (y i) (y (i + 1)) (U i) (U (i + 1)) (hd i) (hp i)
      (hU i) (hU (i + 1))
  · intro i
    exact eps_nonneg (ds i)
  · intro i
    exact eps_lt_two (ds i) (hd i)
  · intro i
    exact CycleBalancedBlock.two_length_le_sum (ds i) (hd i)
  · intro i
    exact hlen i
  · intro i
    show (y (i + r) : ℝ) + 1 = (y i : ℝ) + 1
    rw [hper i]

#print axioms block_step
#print axioms closed_word_lambda

end CollatzConjecture.CycleBlockLambdaBridge
