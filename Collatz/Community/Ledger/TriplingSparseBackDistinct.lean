import Mathlib

/-!
# Distinct I-inputs on a signed inverse path (companion to TriplingSparseForwardCutoff)

The hypothesis `L.Nodup` / `4 ≤ a ∧ a % 3 = 1` of `TriplingSparseForwardCutoff.ratio_pow_le`
comes from: on an integral backward path `v 0 = -1, v 1 = -2, …` of the signed shortcut map `T`
(each `v (i+1)` a D or integral I preimage of `v i`), no value repeats and `-1` never returns
(`back_distinct`, for any map with a fixed start), and an integral I-input `-a` with `a ≥ 2`
has `a ≥ 4`, `a ≡ 1 mod 3` (`input_good`).
-/

namespace CollatzConjecture.TriplingSparseBackDistinct

/-- The signed Collatz map on ℤ (shortcut form). -/
def T (z : ℤ) : ℤ := if z % 2 = 0 then z / 2 else (3 * z + 1) / 2

/-- T inverts D. -/
theorem T_double (x : ℤ) : T (2 * x) = x := by
  unfold T; split_ifs with h <;> omega

/-- T inverts an integral I. -/
theorem T_inv_odd (x y : ℤ) (h : 3 * y = 2 * x - 1) : T y = x := by
  unfold T; split_ifs with h' <;> omega

/-- -1 is a fixed point. -/
theorem T_neg_one : T (-1) = -1 := by decide

theorem iter_back (f : ℤ → ℤ) (v : ℕ → ℤ) (m : ℕ)
    (back : ∀ i, i < m → f (v (i+1)) = v i) :
    ∀ k i, i + k ≤ m → f^[k] (v (i+k)) = v i := by
  intro k
  induction k with
  | zero => intro i _; rfl
  | succ k ih =>
    intro i h
    rw [Function.iterate_succ_apply', show i + (k+1) = (i+k)+1 by omega]
    rw [← Function.iterate_succ_apply' f k]
    rw [Function.iterate_succ_apply, back (i+k) (by omega)]
    exact ih i (by omega)

/-- A backward path from a fixed point `v 0` whose first step leaves it never returns to
`v 0` and never repeats a value. -/
theorem back_distinct (f : ℤ → ℤ) (v : ℕ → ℤ) (m : ℕ)
    (back : ∀ i, i < m → f (v (i+1)) = v i) (fix : f (v 0) = v 0) (h1 : v 1 ≠ v 0) :
    (∀ i, 1 ≤ i → i ≤ m → v i ≠ v 0) ∧
    (∀ i j, 1 ≤ i → i < j → j ≤ m → v i ≠ v j) := by
  have fixk : ∀ n, f^[n] (v 0) = v 0 := fun n => Function.iterate_fixed fix n
  have ret : ∀ i, 1 ≤ i → i ≤ m → v i ≠ v 0 := by
    intro i hi him heq
    have := iter_back f v m back (i-1) 1 (by omega)
    rw [show 1 + (i-1) = i by omega, heq, fixk] at this
    exact h1 this.symm
  refine ⟨ret, ?_⟩
  intro i j hi hij hj heq
  have p : f^[j-i] (v j) = v j := by
    have := iter_back f v m back (j-i) i (by omega)
    rw [show i + (j-i) = j by omega] at this
    rw [this, heq]
  have per : ∀ n, f^[(j-i)*n] (v j) = v j := by
    intro n
    rw [Function.iterate_mul]
    exact Function.iterate_fixed p n
  have e0 : f^[j] (v j) = v 0 := by
    have := iter_back f v m back j 0 (by omega)
    rwa [show 0 + j = j by omega] at this
  have big := per j
  have hle : j ≤ (j-i)*j := Nat.le_mul_of_pos_left j (by omega)
  rw [show (j-i)*j = ((j-i)*j - j) + j by omega, Function.iterate_add_apply, e0, fixk] at big
  exact ret j (by omega) hj big.symm

/-- An I-input magnitude `a ≥ 2` with integral output satisfies `a ≥ 4` and `a ≡ 1 mod 3`. -/
theorem input_good (a : ℤ) (ha : 2 ≤ a) (y : ℤ) (h : 3 * y = 2 * (-a) - 1) :
    4 ≤ a ∧ a % 3 = 1 := by omega

end CollatzConjecture.TriplingSparseBackDistinct
