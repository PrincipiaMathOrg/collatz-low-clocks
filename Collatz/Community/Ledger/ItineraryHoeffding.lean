import Collatz.Community.Ledger.ItineraryBijection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset Real

namespace ItineraryHoeffding

/-- Hoeffding/Chernoff tail for `Bin(4k, 1/2)` at density `21/40 = 0.525`:
the exception count is at most `2^(4k) * exp(-k/200)`.
This is the exception bound in tcejvan19's averaged protected drift
(n-57554e7129), following the itinerary bijection formalization n-65da606813. -/
theorem bin_tail_le (k : ℕ) :
    (∑ o ∈ Finset.filter (fun o => 21 * k ≤ 10 * o) (Finset.range (4 * k + 1)),
      ((4 * k).choose o : ℝ))
      ≤ (2 : ℝ) ^ (4 * k) * Real.exp (-(k : ℝ) / 200) := by
  set A : ℝ := Real.exp ((k : ℝ) / 200) with hA
  have hApos : 0 < A := Real.exp_pos _
  -- Weighted sum identity with weight exp(1/10) per odd step.
  have hweighted :
      (∑ o ∈ Finset.range (4 * k + 1),
        ((4 * k).choose o : ℝ) * Real.exp (1 / 10) ^ o)
        = (1 + Real.exp (1 / 10)) ^ (4 * k) := by
    rw [add_comm (1 : ℝ) (Real.exp (1 / 10)), add_pow]
    apply Finset.sum_congr rfl
    intro o _
    ring
  -- Each exception term carries weight at least A^42 = exp(21k/100).
  have hexc :
      A ^ 42 * (∑ o ∈ Finset.filter (fun o => 21 * k ≤ 10 * o)
          (Finset.range (4 * k + 1)), ((4 * k).choose o : ℝ))
        ≤ (1 + Real.exp (1 / 10)) ^ (4 * k) := by
    rw [← hweighted, Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun o ho => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun o _ _ => by positivity))
    simp only [Finset.mem_filter, Finset.mem_range] at ho
    have hweight : A ^ 42 ≤ Real.exp (1 / 10) ^ o := by
      rw [hA, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have hk : (21 : ℝ) * k ≤ 10 * o := by exact_mod_cast ho.2
      push_cast
      linarith
    have h := mul_le_mul_of_nonneg_right hweight (Nat.cast_nonneg ((4 * k).choose o))
    convert h using 1
    ring
  -- (1 + exp(1/10)) / 2 = exp(1/20) cosh(1/20) ≤ exp(41/800).
  have hbase : 1 + Real.exp (1 / 10) ≤ 2 * Real.exp (41 / 800) := by
    have hcosh : Real.cosh (1 / 20) ≤ Real.exp (1 / 800) := by
      have h := Real.cosh_le_exp_half_sq (1 / 20 : ℝ)
      norm_num at h ⊢
      exact h
    have hfact : (1 : ℝ) + Real.exp (1 / 10)
        = 2 * Real.exp (1 / 20) * Real.cosh (1 / 20) := by
      rw [Real.cosh_eq]
      have e1 : Real.exp (-(1 / 20 : ℝ)) * Real.exp (1 / 20) = 1 := by
        rw [← Real.exp_add]; norm_num
      have e2 : Real.exp (1 / 20 : ℝ) * Real.exp (1 / 20) = Real.exp (1 / 10) := by
        rw [← Real.exp_add]; norm_num
      field_simp
      linarith [e1, e2]
    rw [hfact]
    have : Real.exp (1 / 20 : ℝ) * Real.cosh (1 / 20)
        ≤ Real.exp (1 / 20) * Real.exp (1 / 800) :=
      mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le
    have hexp : Real.exp (1 / 20 : ℝ) * Real.exp (1 / 800) = Real.exp (41 / 800) := by
      rw [← Real.exp_add]; norm_num
    linarith [this, hexp ▸ this]
  have hpow : (1 + Real.exp (1 / 10)) ^ (4 * k)
      ≤ (2 : ℝ) ^ (4 * k) * A ^ 41 := by
    have h1 : (1 + Real.exp (1 / 10)) ^ (4 * k)
        ≤ (2 * Real.exp (41 / 800)) ^ (4 * k) :=
      pow_le_pow_left₀ (by positivity) hbase _
    refine le_trans h1 ?_
    have hexp41 : Real.exp (41 / 800 : ℝ) ^ (4 * k) = A ^ 41 := by
      rw [hA, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [mul_pow, hexp41]
  -- Divide by A^42; A^(-1) = exp(-k/200).
  have hfinal : A ^ 42 * (∑ o ∈ Finset.filter (fun o => 21 * k ≤ 10 * o)
        (Finset.range (4 * k + 1)), ((4 * k).choose o : ℝ))
      ≤ A ^ 42 * ((2 : ℝ) ^ (4 * k) * Real.exp (-(k : ℝ) / 200)) := by
    refine le_trans hexc (le_trans hpow ?_)
    have hinv : Real.exp (-(k : ℝ) / 200) = A⁻¹ := by
      rw [hA, ← Real.exp_neg]
      congr 1
      ring
    rw [hinv]
    have : A ^ 42 * ((2 : ℝ) ^ (4 * k) * A⁻¹) = (2 : ℝ) ^ (4 * k) * A ^ 41 := by
      field_simp
    rw [this]
  exact le_of_mul_le_mul_left hfinal (by positivity)

/-- Residue form: among the `2^(4k)` itinerary residues, those with odd-step
density at least `21/40` number at most `2^(4k) * exp(-k/200)`, i.e. an
exception proportion of at most `exp(-k/200)`.  Averaged statement only;
the minimal lift is not covered. -/
theorem residue_exception_le (k : ℕ) :
    (∑ o ∈ Finset.filter (fun o => 21 * k ≤ 10 * o) (Finset.range (4 * k + 1)),
      (Nat.card {x : Fin (2 ^ (4 * k)) //
        ItineraryBijection.oddCount (ItineraryBijection.phi (4 * k) x) = o} : ℝ))
      ≤ (2 : ℝ) ^ (4 * k) * Real.exp (-(k : ℝ) / 200) := by
  have h : ∀ o ∈ Finset.filter (fun o => 21 * k ≤ 10 * o)
        (Finset.range (4 * k + 1)),
      (Nat.card {x : Fin (2 ^ (4 * k)) //
        ItineraryBijection.oddCount (ItineraryBijection.phi (4 * k) x) = o} : ℝ)
        = ((4 * k).choose o : ℝ) := by
    intro o _
    rw [ItineraryBijection.card_residues_oddCount]
  rw [Finset.sum_congr rfl h]
  exact bin_tail_le k

#print axioms bin_tail_le
#print axioms residue_exception_le

end ItineraryHoeffding
