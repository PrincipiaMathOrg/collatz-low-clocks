import Mathlib
import Collatz.Community.Ledger.CycleLinearFormMinBound

/-!
# A cycle with minimum at least `K²` sits on a convergent of `log₂ 3`

Data as in `CycleLinearFormMinBound`: a finite set `A` of odd cycle elements, the next odd
element `f x`, and `3x+1 = 2^(e x) f x`. Put `K = A.card`, `S = ∑ e`, `m` a lower bound for `A`.

* `ratio_sub_pos` : `0 < S/K - log₂ 3`.
* `ratio_sub_le`  : `S/K - log₂ 3 ≤ 1/(3 m log 2)`.
* `convergent_of_sq_le` : if `K² ≤ m`, then `S/K` (as a rational) is a convergent
  `(logb 2 3).convergent n` of the regular continued fraction of `log₂ 3`
  (Legendre's theorem, `Real.exists_rat_eq_convergent`).

So every cycle with `m ≥ K²` lies on a convergent from above of `log₂ 3`. In particular the
two-level estimate `m/K^2.530 → ∞` (paper, n-c4bffea746) puts every large two-level cycle
on a convergent.
-/

namespace CollatzConjecture.CycleConvergent

open Finset Real CollatzConjecture.CycleLinearFormMinBound

variable {A : Finset ℕ} {f e : ℕ → ℕ} {m : ℕ}

/-- `S/K - log₂ 3 = Λ / (K log 2)`. -/
theorem ratio_sub_eq (hne : A.Nonempty) :
    ((∑ x ∈ A, e x : ℕ) : ℝ) / A.card - Real.logb 2 3
      = (((∑ x ∈ A, e x : ℕ) : ℝ) * Real.log 2 - (A.card : ℝ) * Real.log 3)
          / ((A.card : ℝ) * Real.log 2) := by
  have hK : (0 : ℝ) < A.card := by exact_mod_cast hne.card_pos
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, div_sub_div _ _ hK.ne' hl.ne']

theorem ratio_sub_pos (hpos : ∀ x ∈ A, 0 < x) (hne : A.Nonempty)
    (hmap : ∀ x ∈ A, f x ∈ A) (hinj : Set.InjOn f A)
    (hstep : ∀ x ∈ A, 3 * x + 1 = 2 ^ (e x) * f x) :
    0 < ((∑ x ∈ A, e x : ℕ) : ℝ) / A.card - Real.logb 2 3 := by
  have hK : (0 : ℝ) < A.card := by exact_mod_cast hne.card_pos
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [ratio_sub_eq hne]
  exact div_pos (lambda_pos hpos hne hmap hinj hstep) (mul_pos hK hl)

theorem ratio_sub_le (hne : A.Nonempty) (hm : 0 < m) (hmin : ∀ x ∈ A, m ≤ x)
    (hmap : ∀ x ∈ A, f x ∈ A) (hinj : Set.InjOn f A)
    (hstep : ∀ x ∈ A, 3 * x + 1 = 2 ^ (e x) * f x) :
    ((∑ x ∈ A, e x : ℕ) : ℝ) / A.card - Real.logb 2 3 ≤ 1 / (3 * m * Real.log 2) := by
  have hK : (0 : ℝ) < A.card := by exact_mod_cast hne.card_pos
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [ratio_sub_eq hne, div_le_iff₀ (mul_pos hK hl)]
  calc _ ≤ (A.card : ℝ) / (3 * m) := lambda_le hm hmin hmap hinj hstep
    _ = 1 / (3 * m * Real.log 2) * ((A.card : ℝ) * Real.log 2) := by
      field_simp

/-- **Main theorem.** A cycle whose minimum is at least `K²` has `S/K` equal to a
convergent of `log₂ 3`. -/
theorem convergent_of_sq_le (hpos : ∀ x ∈ A, 0 < x) (hne : A.Nonempty)
    (hmin : ∀ x ∈ A, m ≤ x) (hsq : A.card ^ 2 ≤ m)
    (hmap : ∀ x ∈ A, f x ∈ A) (hinj : Set.InjOn f A)
    (hstep : ∀ x ∈ A, 3 * x + 1 = 2 ^ (e x) * f x) :
    ∃ n, ((∑ x ∈ A, e x : ℕ) : ℚ) / A.card = (Real.logb 2 3).convergent n := by
  have hKn : 0 < A.card := hne.card_pos
  have hm : 0 < m := lt_of_lt_of_le (by positivity) hsq
  have hK : (0 : ℝ) < A.card := by exact_mod_cast hKn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hl : (2 : ℝ) / 3 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  set q : ℚ := ((∑ x ∈ A, e x : ℕ) : ℚ) / A.card with hqdef
  have hq : (q : ℝ) = ((∑ x ∈ A, e x : ℕ) : ℝ) / A.card := by
    rw [hqdef]; push_cast; ring
  -- the denominator of `q` is at most `K`
  have hden : (q.den : ℝ) ≤ A.card := by
    have hd := Rat.den_dvd ((∑ x ∈ A, e x : ℕ) : ℤ) (A.card : ℤ)
    have h1 : Rat.divInt ((∑ x ∈ A, e x : ℕ) : ℤ) (A.card : ℤ) = q := by
      rw [Rat.divInt_eq_div, hqdef]; push_cast; ring
    rw [h1] at hd
    have := Int.le_of_dvd (by exact_mod_cast hKn) hd
    exact_mod_cast this
  have hden0 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hsq' : ((A.card : ℝ)) ^ 2 ≤ m := by exact_mod_cast hsq
  apply Real.exists_rat_eq_convergent
  rw [abs_sub_comm, hq, abs_of_pos (ratio_sub_pos hpos hne hmap hinj hstep)]
  calc _ ≤ 1 / (3 * m * Real.log 2) := ratio_sub_le hne hm hmin hmap hinj hstep
    _ < 1 / (2 * (A.card : ℝ) ^ 2) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      nlinarith
    _ ≤ 1 / (2 * (q.den : ℝ) ^ 2) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (q.den : ℝ) ^ 2 ≤ (A.card : ℝ) ^ 2 := by
        exact pow_le_pow_left₀ hden0.le hden 2
      linarith

end CollatzConjecture.CycleConvergent
