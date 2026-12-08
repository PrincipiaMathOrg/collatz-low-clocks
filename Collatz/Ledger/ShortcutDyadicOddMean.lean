import Collatz.Ledger.ShortcutEndpointChildren
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt

/-! # Centered moments of the physical odd count on a complete block -/

namespace CollatzConjecture

open Finset

private theorem sum_dyadic_children (f : ℕ → ℝ) (t : ℕ) :
    (∑ i ∈ range (2 ^ (t + 1)), f (i + 1)) =
      ∑ i ∈ range (2 ^ t), (f (i + 1) + f (i + 1 + 2 ^ t)) := by
  rw [pow_succ, Nat.mul_two, sum_range_add, sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show 2 ^ t + i + 1 = i + 1 + 2 ^ t by omega]

/-- The average squared deviation of the odd count from half the depth
is exactly one quarter of the depth on a complete dyadic block. -/
theorem shortcutOddCount_dyadic_sq_centered (t : ℕ) :
    (∑ i ∈ range (2 ^ t), ((shortcutOddCount t (i + 1) : ℝ) - (t : ℝ) / 2) ^ 2) =
      (2 : ℝ) ^ t * (t : ℝ) / 4 := by
  induction t with
  | zero => simp [shortcutOddCount]
  | succ t ih =>
    let f := fun n => ((shortcutOddCount (t + 1) n : ℝ) - ((t + 1 : ℕ) : ℝ) / 2) ^ 2
    change (∑ i ∈ range (2 ^ (t + 1)), f (i + 1)) = (2 : ℝ) ^ (t + 1) * ((t + 1 : ℕ) : ℝ) / 4
    calc
      _ = ∑ i ∈ range (2 ^ t), (f (i + 1) + f (i + 1 + 2 ^ t)) := sum_dyadic_children f t
      _ = ∑ i ∈ range (2 ^ t), (2 * ((shortcutOddCount t (i + 1) : ℝ) - (t : ℝ) / 2) ^ 2 + 1 / 2) := by
        apply sum_congr rfl
        intro i _
        have h := shortcutEndpointChildren_sum
          (fun _ k => ((k : ℝ) - ((t + 1 : ℕ) : ℝ) / 2) ^ 2) t (i + 1)
        dsimp only at h
        change f (i + 1) + f (i + 1 + 2 ^ t) = _
        rw [show f (i + 1) + f (i + 1 + 2 ^ t) =
          ((shortcutOddCount t (i + 1) : ℝ) - ((t + 1 : ℕ) : ℝ) / 2) ^ 2 +
          (((shortcutOddCount t (i + 1) + 1 : ℕ) : ℝ) - ((t + 1 : ℕ) : ℝ) / 2) ^ 2 from h]
        push_cast
        ring
      _ = 2 * ((2 : ℝ) ^ t * (t : ℝ) / 4) + (2 : ℝ) ^ t * (1 / 2 : ℝ) := by
        rw [sum_add_distrib, ← mul_sum, ih, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = _ := by push_cast; rw [pow_succ]; ring

/-- Cauchy-Schwarz turns the exact second moment into a bound for the sum
of absolute centered deviations on the first positive dyadic block. -/
theorem shortcutOddCount_dyadic_abs_centered_le (t : ℕ) :
    (∑ i ∈ range (2 ^ t), |(shortcutOddCount t (i + 1) : ℝ) - (t : ℝ) / 2|) ≤
      (2 : ℝ) ^ t * Real.sqrt (t : ℝ) / 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (range (2 ^ t))
    (fun i => |(shortcutOddCount t (i + 1) : ℝ) - (t : ℝ) / 2|) (fun _ => (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, sum_const, card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [shortcutOddCount_dyadic_sq_centered] at h
  have hright : ((2 : ℝ) ^ t * Real.sqrt (t : ℝ) / 2) ^ 2 =
      ((2 : ℝ) ^ t * (t : ℝ) / 4) * (2 : ℝ) ^ t := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ t)]
    ring
  have hsum : 0 ≤ ∑ i ∈ range (2 ^ t), |(shortcutOddCount t (i + 1) : ℝ) - (t : ℝ) / 2| :=
    sum_nonneg (fun _ _ => abs_nonneg _)
  apply (sq_le_sq₀ hsum (by positivity)).1
  rw [hright]
  exact h

private theorem sum_upper_dyadic_reindex (f : ℕ → ℝ) (t : ℕ) :
    (∑ n ∈ Ioc (2 ^ t) (2 ^ (t + 1)), f n) = ∑ i ∈ range (2 ^ t), f (i + 1 + 2 ^ t) := by
  symm
  rw [pow_succ, Nat.mul_two]
  apply sum_bij (fun i _ => i + 1 + 2 ^ t)
  · intro i hi
    have hi' := mem_range.mp hi
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro i hi j hj h
    omega
  · intro n hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
    refine ⟨n - 2 ^ t - 1, mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rfl

/-- Translating by a full parity period preserves the absolute centered
moment in the actual upper dyadic shell. -/
theorem shortcutOddCount_upperBlock_abs_centered_le (t : ℕ) :
    (∑ n ∈ Ioc (2 ^ t) (2 ^ (t + 1)), |(shortcutOddCount t n : ℝ) - (t : ℝ) / 2|) ≤
      (2 : ℝ) ^ t * Real.sqrt (t : ℝ) / 2 := by
  rw [sum_upper_dyadic_reindex]
  calc
    _ = ∑ i ∈ range (2 ^ t), |(shortcutOddCount t (i + 1) : ℝ) - (t : ℝ) / 2| := by
      apply sum_congr rfl
      intro i _
      rw [show shortcutOddCount t (i + 1 + 2 ^ t) = shortcutOddCount t (i + 1) by
        simpa only [mul_one] using shortcutOddCount_add_pow t (i + 1) 1]
    _ ≤ _ := shortcutOddCount_dyadic_abs_centered_le t

end CollatzConjecture
