import Collatz.Ledger.ShortcutRareEndpoints

/-! # The growing affine score in a rare endpoint test -/

namespace CollatzConjecture

open Finset Function

/-- The terminal height pulled back by the linear part of its parity word. -/
noncomputable def shortcutEndpointScore (m n : ℕ) : ℝ :=
  (2 : ℝ)^m * (shortcutStep^[m] n : ℝ) / (3 : ℝ)^shortcutOddCount m n

/-- An even input leaves the score unchanged. An odd input adds the reciprocal
of the new odd numerator multiplied by the previous dyadic denominator. -/
theorem shortcutEndpointScore_succ (m n : ℕ) :
    shortcutEndpointScore (m + 1) n = shortcutEndpointScore m n +
      if Even (shortcutStep^[m] n) then 0
      else (2 : ℝ)^m / (3 : ℝ)^(shortcutOddCount m n + 1) := by
  let y := shortcutStep^[m] n
  have hy : shortcutStep^[m + 1] n = shortcutStep y := iterate_succ_apply' ..
  have hc : shortcutOddCount (m + 1) n = shortcutOddCount m n + if Even y then 0 else 1 := by
    rw [shortcutOddCount_add]
    simp [shortcutOddCount, y]
  unfold shortcutEndpointScore
  rw [hy, hc, pow_succ (2 : ℝ)]
  change (2 : ℝ)^m * 2 * (shortcutStep y : ℝ) /
    (3 : ℝ)^(shortcutOddCount m n + if Even y then 0 else 1) =
    (2 : ℝ)^m * (y : ℝ) / (3 : ℝ)^shortcutOddCount m n +
      if Even y then 0 else (2 : ℝ)^m / (3 : ℝ)^(shortcutOddCount m n + 1)
  by_cases he : Even y
  · have hd : 2 * shortcutStep y = y := by
      rw [shortcutStep, ite_eq_left he]
      rw [Nat.even_iff] at he
      omega
    have hdR : 2 * (shortcutStep y : ℝ) = y := by exact_mod_cast hd
    simp only [he, ite_true, add_zero, mul_assoc, hdR]
  · have hd : 2 * shortcutStep y = 3 * y + 1 := by
      rw [shortcutStep, ite_eq_right he]
      rw [Nat.even_iff] at he
      omega
    have hdR : 2 * (shortcutStep y : ℝ) = 3 * (y : ℝ) + 1 := by exact_mod_cast hd
    simp only [he, ite_false, mul_assoc, hdR, pow_succ (3 : ℝ)]
    ring

/-- The score is the initial label plus the sum of all odd affine increments. -/
theorem shortcutEndpointScore_eq_sum (m n : ℕ) :
    shortcutEndpointScore m n = (n : ℝ) +
      ∑ j ∈ range m, if Even (shortcutStep^[j] n) then 0
        else (2 : ℝ)^j / (3 : ℝ)^(shortcutOddCount j n + 1) := by
  induction m with
  | zero => simp [shortcutEndpointScore, shortcutOddCount]
  | succ j ih => rw [shortcutEndpointScore_succ, ih, sum_range_succ, add_assoc]

/-- The normalized cutoff at one depth holds if and only if the accumulated
affine score stays within the origin budget. -/
theorem shortcutEndpointScore_le_iff (m n X : ℕ) :
    shortcutEndpointScore m n ≤ (X : ℝ) ↔
      2^m * shortcutStep^[m] n ≤ 3^shortcutOddCount m n * X := by
  unfold shortcutEndpointScore
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 3^shortcutOddCount m n), mul_comm (X : ℝ)]
  exact_mod_cast (Iff.rfl : (2 : ℝ)^m * (shortcutStep^[m] n : ℝ) ≤
    (3 : ℝ)^shortcutOddCount m n * (X : ℝ) ↔ _)

/-- Removing the first step scales the remaining score by two on an even
input or by two thirds on an odd input. -/
theorem shortcutEndpointScore_succ_start (m n : ℕ) :
    shortcutEndpointScore (m + 1) n =
      (if Even n then (2 : ℝ) else 2 / 3) * shortcutEndpointScore m (shortcutStep n) := by
  unfold shortcutEndpointScore
  rw [iterate_succ_apply, shortcutOddCount, pow_succ (2 : ℝ)]
  by_cases he : Even n
  · simp only [he, ite_true, add_zero]
    ring
  · simp only [he, ite_false, pow_succ (3 : ℝ)]
    ring

/-- Extending a word can only increase its affine score. -/
theorem shortcutEndpointScore_mono (n : ℕ) : Monotone (fun j => shortcutEndpointScore j n) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [shortcutEndpointScore_succ]
  exact le_add_of_nonneg_right (by split <;> positivity)

/-- A single odd input exceeding the residual score budget rules out the rare
endpoint at every extension of that prefix. -/
theorem shortcutEndpoint_increment_le_budget {m j n X : ℕ} (hj : j < m)
    (hodd : Odd (shortcutStep^[j] n))
    (hrare : 2^m * shortcutStep^[m] n ≤ 3^shortcutOddCount m n * X) :
    (2 : ℝ)^j / (3 : ℝ)^(shortcutOddCount j n + 1) ≤ (X : ℝ) - n := by
  have hmono := shortcutEndpointScore_mono n
  have hzero : shortcutEndpointScore 0 n = n := by simp [shortcutEndpointScore, shortcutOddCount]
  have hleft := hmono (Nat.zero_le j)
  change shortcutEndpointScore 0 n ≤ shortcutEndpointScore j n at hleft
  rw [hzero] at hleft
  have hright := (hmono (Nat.succ_le_of_lt hj)).trans ((shortcutEndpointScore_le_iff m n X).2 hrare)
  change shortcutEndpointScore (j + 1) n ≤ (X : ℝ) at hright
  rw [shortcutEndpointScore_succ, ite_eq_right (Nat.not_even_iff_odd.mpr hodd)] at hright
  linarith

/-- At a fixed cutoff, once the dyadic sample covers the origin range, increasing
word depth can only remove rare endpoints. -/
theorem shortcutSmallEndpointCountAt_antitone_depth {a m M : ℕ} (ha : a ≤ m) (hm : m ≤ M) :
    shortcutSmallEndpointCountAt M a ≤ shortcutSmallEndpointCountAt m a := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨_, hrare⟩ := Finset.mem_filter.mp hi
  have hscore := (shortcutEndpointScore_le_iff M (i + 1) (2^a)).2 hrare
  have hsmall := (shortcutEndpointScore_mono (i + 1) (Nat.zero_le M)).trans hscore
  have hone : shortcutEndpointScore 0 (i + 1) = ((i + 1 : ℕ) : ℝ) := by
    simp [shortcutEndpointScore, shortcutOddCount]
  change shortcutEndpointScore 0 (i + 1) ≤ ((2^a : ℕ) : ℝ) at hsmall
  rw [hone] at hsmall
  have hpow : 2^a ≤ (2 : ℕ)^m := Nat.pow_le_pow_right (by decide) ha
  have hbound : i + 1 ≤ 2^a := by exact_mod_cast hsmall
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
  apply (shortcutEndpointScore_le_iff m (i + 1) (2^a)).1
  exact (shortcutEndpointScore_mono (i + 1) hm).trans hscore

#print axioms shortcutEndpointScore_succ
#print axioms shortcutEndpointScore_eq_sum
#print axioms shortcutEndpointScore_le_iff
#print axioms shortcutEndpointScore_succ_start
#print axioms shortcutEndpointScore_mono
#print axioms shortcutEndpoint_increment_le_budget
#print axioms shortcutSmallEndpointCountAt_antitone_depth

end CollatzConjecture
