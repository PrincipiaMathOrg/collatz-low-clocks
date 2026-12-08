import Collatz.Ledger.ShortcutEndpointHarmonic

/-! # Finite harmonic transport of powers of the shortcut survival weight -/

namespace CollatzConjecture

open Finset Function

/-- Separate the survival factor of the first step from the remaining path. -/
theorem shortcutSurvival_succ_start (m n : ℕ) :
    shortcutSurvival (m + 1) n = shortcutSurvival 1 n * shortcutSurvival m (shortcutStep n) := by
  rw [Nat.add_comm m 1, shortcutSurvival, shortcutPrefixCorrection_add,
    iterate_one, neg_add, Real.exp_add]
  rfl

private theorem shortcutSurvival_one_of_even {n : ℕ} (he : Even n) :
    shortcutSurvival 1 n = 1 := by
  simp [shortcutSurvival, shortcutPrefixCorrection, shortcutLogCorrection, he]

private theorem shortcutSurvival_one_div_of_odd {n : ℕ} (ho : Odd n) :
    shortcutSurvival 1 n / (n : ℝ) = (3 / 2 : ℝ) / (shortcutStep n : ℝ) := by
  simpa [shortcutOddCount, Nat.not_even_iff_odd.mpr ho] using
    shortcutSurvival_div_eq_endpoint 1 ho.pos

/-- At an odd input the first survival factor can be read directly from
the image `y`: it is `1 - 1/(2*y)`. -/
theorem shortcutSurvival_one_eq_odd_image_factor {n : ℕ} (ho : Odd n) :
    shortcutSurvival 1 n = 1 - 1 / (2 * (shortcutStep n : ℝ)) := by
  have hy : 2 * shortcutStep n = 3 * n + 1 := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
    have hn := Nat.odd_iff.mp ho
    omega
  have hyR : (0 : ℝ) < shortcutStep n := by
    exact_mod_cast (show 0 < shortcutStep n by omega)
  have hnR : (0 : ℝ) < n := by exact_mod_cast ho.pos
  have htwo : 2 * (shortcutStep n : ℝ) = 3 * (n : ℝ) + 1 := by exact_mod_cast hy
  have hhalf : (3 / 2 : ℝ) * (n : ℝ) = (shortcutStep n : ℝ) - 1 / 2 := by linarith
  calc
    _ = ((3 / 2 : ℝ) / (shortcutStep n : ℝ)) * (n : ℝ) :=
      (div_eq_iff hnR.ne').1 (shortcutSurvival_one_div_of_odd ho)
    _ = ((3 / 2 : ℝ) * (n : ℝ)) / (shortcutStep n : ℝ) := by ring
    _ = _ := by rw [hhalf, sub_div, div_self hyR.ne', div_div]

/-- For the even branch every power of the survival weight reindexes with
the same factor one half. -/
theorem shortcutPoweredSurvival_succ_even (m s : ℕ) {n : ℕ} (hn : 0 < n) (he : Even n) :
    shortcutSurvival (m + 1) n ^ s / (n : ℝ) =
      (1 / 2 : ℝ) * (shortcutSurvival m (shortcutStep n) ^ s / (shortcutStep n : ℝ)) := by
  have hbase : (1 : ℝ) / (n : ℝ) = (1 / 2 : ℝ) / (shortcutStep n : ℝ) := by
    simpa [shortcutSurvival_one_of_even he, shortcutOddCount, he] using
      shortcutSurvival_div_eq_endpoint 1 hn
  rw [shortcutSurvival_succ_start, shortcutSurvival_one_of_even he, one_mul]
  calc
    _ = (1 / (n : ℝ)) * shortcutSurvival m (shortcutStep n) ^ s := by ring
    _ = _ := by rw [hbase]; ring

/-- Reindex positive powers on the odd branch. One power of the first
survival factor cancels the difference between the two harmonic denominators. -/
theorem shortcutPoweredSurvival_succ_odd (m p : ℕ) {n : ℕ} (ho : Odd n) :
    shortcutSurvival (m + 1) n ^ (p + 1) / (n : ℝ) =
      (3 / 2 : ℝ) * (shortcutSurvival 1 n ^ p *
        (shortcutSurvival m (shortcutStep n) ^ (p + 1) / (shortcutStep n : ℝ))) := by
  calc
    _ = (shortcutSurvival 1 n / (n : ℝ)) * (shortcutSurvival 1 n ^ p *
        shortcutSurvival m (shortcutStep n) ^ (p + 1)) := by
      rw [shortcutSurvival_succ_start, mul_pow, pow_succ (shortcutSurvival 1 n)]
      ring
    _ = _ := by rw [shortcutSurvival_one_div_of_odd ho]; ring

/-- At a finite source cutoff, the even image keeps the factor one half and
the odd image uses only its image residue and the leftover power of the first
survival factor. -/
theorem harmonicSum_shortcutPoweredSurvival_succ (m p N : ℕ) :
    harmonicSum (fun n => shortcutSurvival (m + 1) n ^ (p + 1)) N =
      (1 / 2 : ℝ) * harmonicSum (fun y => shortcutSurvival m y ^ (p + 1)) (N / 2) +
      (3 / 2 : ℝ) * harmonicResidueTwoSum
        (fun y => (1 - 1 / (2 * (y : ℝ))) ^ p * shortcutSurvival m y ^ (p + 1))
        ((3 * N + 1) / 2) := by
  unfold harmonicSum harmonicResidueTwoSum
  rw [← sum_filter_add_sum_filter_not (Icc 1 N) Even
    (fun n => shortcutSurvival (m + 1) n ^ (p + 1) / (n : ℝ)), mul_sum, mul_sum]
  congr 1
  · apply sum_bij (fun n _ => n / 2)
    · intro n hn
      simp only [mem_filter, mem_Icc, Nat.even_iff] at hn
      simp only [mem_Icc]
      omega
    · intro n hn z hz h
      simp only [mem_filter, mem_Icc, Nat.even_iff] at hn hz
      omega
    · intro y hy
      simp only [mem_Icc] at hy
      refine ⟨2 * y, ?_, by omega⟩
      simp only [mem_filter, mem_Icc, Nat.even_iff]
      omega
    · intro n hn
      have he := (mem_filter.mp hn).2
      have hnpos := (mem_Icc.mp (mem_filter.mp hn).1).1
      simpa only [shortcutStep, ite_eq_left he] using
        shortcutPoweredSurvival_succ_even m (p + 1) hnpos he
  · apply sum_bij (fun n _ => (3 * n + 1) / 2)
    · intro n hn
      simp only [mem_filter, mem_Icc, Nat.even_iff] at hn ⊢
      omega
    · intro n hn z hz h
      omega
    · intro y hy
      simp only [mem_filter, mem_Icc] at hy
      refine ⟨(2 * y - 1) / 3, ?_, by omega⟩
      simp only [mem_filter, mem_Icc, Nat.even_iff]
      omega
    · intro n hn
      have hnot := (mem_filter.mp hn).2
      have ho := Nat.not_even_iff_odd.mp hnot
      have h := shortcutPoweredSurvival_succ_odd m p ho
      rw [shortcutSurvival_one_eq_odd_image_factor ho] at h
      simpa only [shortcutStep, ite_eq_right hnot, mul_div_assoc] using h

/-- The part of the odd image sum removed by the extra power of its first
survival factor. -/
noncomputable def shortcutPoweredOddLoss (m p N : ℕ) : ℝ :=
  harmonicResidueTwoSum (fun y => (1 - (1 - 1 / (2 * (y : ℝ))) ^ p) *
    shortcutSurvival m y ^ (p + 1)) N

private theorem one_sub_pow_le_nat_mul_one_sub {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (p : ℕ) :
    1 - a ^ p ≤ (p : ℝ) * (1 - a) := by
  induction p with
  | zero => simp
  | succ p ih =>
    calc
      1 - a ^ (p + 1) = (1 - a ^ p) + a ^ p * (1 - a) := by rw [pow_succ]; ring
      _ ≤ (p : ℝ) * (1 - a) + 1 * (1 - a) :=
        add_le_add ih (mul_le_mul_of_nonneg_right (pow_le_one₀ ha₀ ha₁) (sub_nonneg.mpr ha₁))
      _ = ((p + 1 : ℕ) : ℝ) * (1 - a) := by push_cast; ring

private theorem shortcutPoweredOddLoss_summand_bounds (m p : ℕ) {y : ℕ} (hy : 1 ≤ y) :
    let c := (1 - (1 - 1 / (2 * (y : ℝ))) ^ p) * shortcutSurvival m y ^ (p + 1) / (y : ℝ)
    0 ≤ c ∧ c ≤ ((p : ℝ) / 2) * (1 / (y : ℝ) ^ 2) := by
  let g : ℝ := 1 - 1 / (2 * (y : ℝ))
  change 0 ≤ (1 - g ^ p) * shortcutSurvival m y ^ (p + 1) / (y : ℝ) ∧
    (1 - g ^ p) * shortcutSurvival m y ^ (p + 1) / (y : ℝ) ≤
      ((p : ℝ) / 2) * (1 / (y : ℝ) ^ 2)
  have hyR : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hypos : (0 : ℝ) < y := by linarith
  have hg₀ : 0 ≤ g := by
    dsimp [g]
    apply sub_nonneg.mpr
    rw [div_le_iff₀ (show (0 : ℝ) < 2 * (y : ℝ) by positivity), one_mul]
    linarith
  have hg₁ : g ≤ 1 := sub_le_self _ (by positivity)
  have hsurv₀ : 0 ≤ shortcutSurvival m y := (Real.exp_pos _).le
  have hsurv₁ : shortcutSurvival m y ≤ 1 := by
    rw [shortcutSurvival, ← Real.exp_zero, Real.exp_le_exp]
    exact neg_nonpos.mpr (sum_nonneg (fun j _ => shortcutLogCorrection_nonneg _))
  have hnonneg : 0 ≤ 1 - g ^ p := sub_nonneg.mpr (pow_le_one₀ hg₀ hg₁)
  refine ⟨div_nonneg (mul_nonneg hnonneg (pow_nonneg hsurv₀ _)) hypos.le, ?_⟩
  calc
    _ ≤ (1 - g ^ p) * 1 / (y : ℝ) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_one₀ hsurv₀ hsurv₁) hnonneg) hypos.le
    _ ≤ (p : ℝ) * (1 - g) / (y : ℝ) := by
      rw [mul_one]
      exact div_le_div_of_nonneg_right (one_sub_pow_le_nat_mul_one_sub hg₀ hg₁ p) hypos.le
    _ = _ := by dsimp [g]; field_simp; ring

/-- The correction has a summable reciprocal-square majorant at each fixed
power, uniformly in the path length. -/
theorem shortcutPoweredOddLoss_bounds (m p N : ℕ) :
    0 ≤ shortcutPoweredOddLoss m p N ∧ shortcutPoweredOddLoss m p N ≤
      ((p : ℝ) / 2) * ∑ y ∈ (Icc 1 N).filter (fun y => y % 3 = 2), 1 / (y : ℝ) ^ 2 := by
  rw [shortcutPoweredOddLoss, harmonicResidueTwoSum, mul_sum]
  refine ⟨sum_nonneg ?_, sum_le_sum ?_⟩
  · intro y hy
    exact (shortcutPoweredOddLoss_summand_bounds m p (mem_Icc.mp (mem_filter.mp hy).1).1).1
  · intro y hy
    exact (shortcutPoweredOddLoss_summand_bounds m p (mem_Icc.mp (mem_filter.mp hy).1).1).2

/-- The signed residue comparison is the finite time change, the two
moving annuli, and the nonnegative odd-image loss. -/
theorem harmonicShortcutPoweredSurvival_signed_balance (m p N : ℕ) :
    let F := fun y => shortcutSurvival m y ^ (p + 1)
    let U := (3 * N + 1) / 2
    (3 / 2 : ℝ) * harmonicResidueContrast F N =
      (harmonicSum (fun n => shortcutSurvival (m + 1) n ^ (p + 1)) N - harmonicSum F N) +
      (1 / 2 : ℝ) * (harmonicSum F N - harmonicSum F (N / 2)) -
      (3 / 2 : ℝ) * (harmonicResidueTwoSum F U - harmonicResidueTwoSum F N) +
      (3 / 2 : ℝ) * shortcutPoweredOddLoss m p U := by
  dsimp only
  have hsplit : harmonicResidueTwoSum
      (fun y => (1 - 1 / (2 * (y : ℝ))) ^ p * shortcutSurvival m y ^ (p + 1))
      ((3 * N + 1) / 2) = harmonicResidueTwoSum (fun y => shortcutSurvival m y ^ (p + 1))
        ((3 * N + 1) / 2) - shortcutPoweredOddLoss m p ((3 * N + 1) / 2) := by
    simp only [shortcutPoweredOddLoss, harmonicResidueTwoSum, ← sum_sub_distrib]
    exact sum_congr rfl (fun y _ => by ring)
  rw [harmonicSum_shortcutPoweredSurvival_succ, hsplit, harmonicResidueContrast]
  ring

end CollatzConjecture
