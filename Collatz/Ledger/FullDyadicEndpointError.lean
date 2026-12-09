import Collatz.Ledger.ShortcutEndpointChildren
import Collatz.Ledger.ShortcutEndpointPrefixScore

/-! # Exact affine endpoint errors on a complete positive dyadic block -/

namespace CollatzConjecture

open Finset Function

private theorem fullDyadic_sum_children (f : ℕ → ℝ) (t : ℕ) :
    (∑ i ∈ range (2 ^ (t+1)), f (i+1)) =
      ∑ i ∈ range (2 ^ t), (f (i+1) + f (i+1+2^t)) := by
  rw [pow_succ, Nat.mul_two, sum_range_add, sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show 2^t+i+1=i+1+2^t by omega]

noncomputable def shortcutNormalizedEndpointError (t n : ℕ) : ℝ :=
  shortcutEndpointScore t n / (2 : ℝ)^t - (n : ℝ)/(2 : ℝ)^t

/-- The normalized actual endpoint differs from the normalized source
by the nonnegative affine correction. -/
theorem shortcutNormalizedEndpointError_eq (t n : ℕ) :
    shortcutNormalizedEndpointError t n =
      (shortcutStep^[t] n : ℝ)/(3 : ℝ)^shortcutOddCount t n - (n : ℝ)/(2 : ℝ)^t := by
  unfold shortcutNormalizedEndpointError shortcutEndpointScore
  field_simp

theorem shortcutNormalizedEndpointError_nonneg (t n : ℕ) :
    0 ≤ shortcutNormalizedEndpointError t n := by
  have h := shortcutEndpointScore_mono n (Nat.zero_le t)
  change shortcutEndpointScore 0 n ≤ shortcutEndpointScore t n at h
  have hzero : shortcutEndpointScore 0 n = (n : ℝ) := by simp [shortcutEndpointScore, shortcutOddCount]
  rw [hzero] at h
  unfold shortcutNormalizedEndpointError
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right h (by positivity))

private theorem fullDyadic_endpoint_lift (t n : ℕ) :
    shortcutStep^[t] (n+2^t) = shortcutStep^[t] n + 3^shortcutOddCount t n := by
  simpa only [mul_one, shortcutSlope_eq_three_pow] using shortcutIterate_add_pow t n 1

private theorem fullDyadic_count_lift (t n : ℕ) :
    shortcutOddCount t (n+2^t) = shortcutOddCount t n := by
  simpa only [mul_one] using shortcutOddCount_add_pow t n 1

private theorem fullDyadic_endpoint_even_flip (t n : ℕ) :
    Even (shortcutStep^[t] (n+2^t)) ↔ ¬Even (shortcutStep^[t] n) := by
  rw [fullDyadic_endpoint_lift, Nat.even_iff, Nat.even_iff]
  have ho : Odd ((3 : ℕ)^shortcutOddCount t n) := (by decide : Odd (3 : ℕ)).pow
  have h := Nat.odd_iff.mp ho
  omega

private theorem normalizedError_lift (t n : ℕ) :
    shortcutNormalizedEndpointError t (n+2^t) = shortcutNormalizedEndpointError t n := by
  rw [shortcutNormalizedEndpointError_eq, shortcutNormalizedEndpointError_eq,
    fullDyadic_endpoint_lift, fullDyadic_count_lift]
  push_cast
  field_simp
  ring

private theorem normalizedError_succ (t n : ℕ) :
    shortcutNormalizedEndpointError (t+1) n = shortcutNormalizedEndpointError t n/2 +
      if Even (shortcutStep^[t] n) then 0 else 1/(6*(3 : ℝ)^shortcutOddCount t n) := by
  unfold shortcutNormalizedEndpointError
  rw [shortcutEndpointScore_succ, pow_succ (2 : ℝ)]
  split_ifs with h
  · ring
  · rw [pow_succ (3 : ℝ)]
    field_simp
    ring

private theorem normalizedError_child_sum (t n : ℕ) :
    shortcutNormalizedEndpointError (t+1) n + shortcutNormalizedEndpointError (t+1) (n+2^t) =
      shortcutNormalizedEndpointError t n + (1/6) * (1/(3 : ℝ)^shortcutOddCount t n) := by
  rw [normalizedError_succ, normalizedError_succ, normalizedError_lift, fullDyadic_count_lift]
  by_cases h : Even (shortcutStep^[t] n)
  · have hlift : ¬Even (shortcutStep^[t] (n+2^t)) := fun he => (fullDyadic_endpoint_even_flip t n).1 he h
    rw [ite_eq_left h, ite_eq_right hlift]
    ring
  · have hlift := (fullDyadic_endpoint_even_flip t n).2 h
    rw [ite_eq_right h, ite_eq_left hlift]
    ring

/-- The reciprocal power of three has an exact full-block moment by
the one-even-child and one-odd-child parity recursion. -/
theorem shortcut_fullDyadic_invThreeCount_sum (t : ℕ) :
    (∑ i ∈ range (2 ^ t), 1/(3 : ℝ)^shortcutOddCount t (i+1)) = (4/3 : ℝ)^t := by
  induction t with
  | zero => simp [shortcutOddCount]
  | succ t ih =>
    rw [fullDyadic_sum_children (fun n => 1/(3 : ℝ)^shortcutOddCount (t+1) n) t]
    calc
      _ = ∑ i ∈ range (2 ^ t), (4/3 : ℝ) * (1/(3 : ℝ)^shortcutOddCount t (i+1)) := by
        apply sum_congr rfl
        intro i _
        have h := shortcutEndpointChildren_sum (fun _ k => 1/(3 : ℝ)^k) t (i+1)
        dsimp only at h
        rw [h, pow_succ (3 : ℝ)]
        field_simp
        ring
      _ = _ := by rw [← mul_sum, ih, pow_succ, mul_comm]

/-- Exact sum of normalized affine endpoint corrections. After division by
the block size the mean is `[ (2/3)^t - (1/2)^t ] / 2`. -/
theorem shortcut_fullDyadic_normalizedEndpointError_sum (t : ℕ) :
    (∑ i ∈ range (2 ^ t), shortcutNormalizedEndpointError t (i+1)) =
      ((4/3 : ℝ)^t - 1)/2 := by
  induction t with
  | zero => simp [shortcutNormalizedEndpointError, shortcutEndpointScore, shortcutOddCount]
  | succ t ih =>
    rw [fullDyadic_sum_children]
    simp_rw [normalizedError_child_sum]
    rw [sum_add_distrib, ← mul_sum, ih, shortcut_fullDyadic_invThreeCount_sum, pow_succ]
    ring

/-- Unscaled error between the actual endpoint and the homogeneous
parity-word evolution of the start. -/
noncomputable def shortcutAbsoluteEndpointError (t n : ℕ) : ℝ :=
  (3 : ℝ)^shortcutOddCount t n * shortcutNormalizedEndpointError t n

theorem shortcutAbsoluteEndpointError_eq (t n : ℕ) :
    shortcutAbsoluteEndpointError t n = (shortcutStep^[t] n : ℝ) -
      (3 : ℝ)^shortcutOddCount t n * (n : ℝ)/(2 : ℝ)^t := by
  unfold shortcutAbsoluteEndpointError
  rw [shortcutNormalizedEndpointError_eq]
  field_simp

private theorem absoluteError_child_sum (t n : ℕ) :
    shortcutAbsoluteEndpointError (t+1) n + shortcutAbsoluteEndpointError (t+1) (n+2^t) =
      2*shortcutAbsoluteEndpointError t n + 1/2 := by
  obtain ⟨⟨_, _, hec⟩, ⟨_, _, hoc⟩⟩ := shortcutEndpointChildren t n
  unfold shortcutAbsoluteEndpointError
  rw [normalizedError_succ, normalizedError_succ, normalizedError_lift, fullDyadic_count_lift]
  by_cases h : Even (shortcutStep^[t] n)
  · have hlift : ¬Even (shortcutStep^[t] (n+2^t)) := fun he => (fullDyadic_endpoint_even_flip t n).1 he h
    simp only [h, ite_true] at hec hoc
    rw [hec, hoc, ite_eq_left h, ite_eq_right hlift, pow_succ (3 : ℝ)]
    field_simp
    ring
  · have hlift := (fullDyadic_endpoint_even_flip t n).2 h
    simp only [h, ite_false] at hec hoc
    rw [hec, hoc, ite_eq_right h, ite_eq_left hlift, pow_succ (3 : ℝ)]
    field_simp
    ring

/-- The unscaled affine error has mean exactly `t/4` on the block. -/
theorem shortcut_fullDyadic_absoluteEndpointError_sum (t : ℕ) :
    (∑ i ∈ range (2 ^ t), shortcutAbsoluteEndpointError t (i+1)) = (2 : ℝ)^t * (t : ℝ)/4 := by
  induction t with
  | zero => simp [shortcutAbsoluteEndpointError, shortcutNormalizedEndpointError,
      shortcutEndpointScore, shortcutOddCount]
  | succ t ih =>
    rw [fullDyadic_sum_children]
    simp_rw [absoluteError_child_sum]
    rw [sum_add_distrib, ← mul_sum, ih, sum_const, card_range, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    push_cast
    ring

/-- A uniformly Lipschitz endpoint test can be replaced by its source test
at the exact summed error, with any bounded source weights. The test may
depend on the final odd count. -/
theorem shortcut_fullDyadic_normalized_weightedTest_le (t : ℕ) (w : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ) {W L : ℝ} (hW : 0 ≤ W) (hw : ∀ n, |w n| ≤ W)
    (hF : ∀ k x y, |F k x - F k y| ≤ L * |x-y|) :
    |∑ i ∈ range (2 ^ t), w (i+1) *
      (F (shortcutOddCount t (i+1)) ((shortcutStep^[t] (i+1) : ℝ)/
          (3 : ℝ)^shortcutOddCount t (i+1)) -
        F (shortcutOddCount t (i+1)) (((i+1 : ℕ) : ℝ)/(2 : ℝ)^t))| ≤
      (W*L) * (((4/3 : ℝ)^t - 1)/2) := by
  let g (n : ℕ) := F (shortcutOddCount t n) ((shortcutStep^[t] n : ℝ)/
      (3 : ℝ)^shortcutOddCount t n) - F (shortcutOddCount t n) ((n : ℝ)/(2 : ℝ)^t)
  have hg (n : ℕ) : |g n| ≤ L * shortcutNormalizedEndpointError t n := by
    have h := hF (shortcutOddCount t n) ((shortcutStep^[t] n : ℝ)/(3 : ℝ)^shortcutOddCount t n)
      ((n : ℝ)/(2 : ℝ)^t)
    rw [← shortcutNormalizedEndpointError_eq, abs_of_nonneg (shortcutNormalizedEndpointError_nonneg t n)] at h
    exact h
  change |∑ i ∈ range (2 ^ t), w (i+1) * g (i+1)| ≤ _
  calc
    _ ≤ ∑ i ∈ range (2 ^ t), |w (i+1) * g (i+1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (2 ^ t), (W*L) * shortcutNormalizedEndpointError t (i+1) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, mul_assoc]
      exact mul_le_mul (hw (i+1)) (hg (i+1)) (abs_nonneg _) hW
    _ = _ := by rw [← mul_sum, shortcut_fullDyadic_normalizedEndpointError_sum]

#print axioms shortcutNormalizedEndpointError_eq
#print axioms shortcutNormalizedEndpointError_nonneg
#print axioms shortcut_fullDyadic_invThreeCount_sum
#print axioms shortcut_fullDyadic_normalizedEndpointError_sum
#print axioms shortcutAbsoluteEndpointError_eq
#print axioms shortcut_fullDyadic_absoluteEndpointError_sum
#print axioms shortcut_fullDyadic_normalized_weightedTest_le

end CollatzConjecture
