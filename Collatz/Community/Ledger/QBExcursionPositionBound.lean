import Mathlib

namespace CollatzConjecture.QBExcursionPositionBound

open Finset

/-- Position form of the Q(B) excursion bound: only steps with
`D j ≥ 3` can pay for a positive excursion.  Abstract core with
`B : ℕ → ℚ`, `D : ℕ → ℤ`, `q : ℕ → ℕ`, recurrence
`B (j+1) = (3^(q j) * B j + (1 - 3^(2 - D (j+1)))) / 2`.
The identification of `B, D, q` with the concrete Q(B) profile and
any sign conclusion for the ray remain outside this file. -/
theorem excursion_bound (B : ℕ → ℚ) (D : ℕ → ℤ) (q : ℕ → ℕ)
    (a t : ℕ) (hat : a ≤ t) (hBa : B a ≤ 0)
    (hq : ∀ j, q j ≤ 1)
    (hrec : ∀ j, a ≤ j → j < t →
      B (j + 1) = (3 ^ (q j) * B j + (1 - (3 : ℚ) ^ (2 - D (j + 1)))) / 2) :
    B t ≤ ∑ j ∈ (Finset.Ioc a t).filter (fun j => 3 ≤ D j),
      (1 - (3 : ℚ) ^ (2 - D j)) * (1 / 2) * (3 / 2) ^ (t - j) := by
  -- Auxiliary sum with an indicator, easier for induction.
  set S : ℕ → ℚ := fun j =>
    ∑ i ∈ Finset.Ioc a j,
      if 3 ≤ D i then (1 - (3 : ℚ) ^ (2 - D i)) * (1 / 2) * (3 / 2) ^ (j - i)
      else 0 with hS
  have hterm_nonneg : ∀ i j : ℕ, 3 ≤ D i →
      0 ≤ (1 - (3 : ℚ) ^ (2 - D i)) * (1 / 2) * (3 / 2) ^ (j - i) := by
    intro i j hi
    have hpow : (3 : ℚ) ^ (2 - D i) ≤ 1 := by
      rw [← zpow_zero (3 : ℚ)]
      apply zpow_le_zpow_right₀ (by norm_num)
      omega
    positivity
  have hS_nonneg : ∀ j, 0 ≤ S j := by
    intro j
    apply Finset.sum_nonneg
    intro i _
    split_ifs with hi
    · exact hterm_nonneg i j hi
    · exact le_refl 0
  have key : ∀ j, a ≤ j → j ≤ t → B j ≤ S j := by
    intro j
    induction j with
    | zero =>
      intro haj _
      interval_cases a
      · simp [hS] at *
        exact hBa
    | succ j ih =>
      intro haj hjt
      by_cases hja : a = j + 1
      · subst hja
        simp [hS]
        exact hBa
      · have haj' : a ≤ j := by omega
        have hjt' : j < t := by omega
        have ihj : B j ≤ S j := ih haj' (by omega)
        -- Split off the top term of S (j+1).
        have hsplit : S (j + 1) = (3 / 2) * S j +
            (if 3 ≤ D (j + 1) then
              (1 - (3 : ℚ) ^ (2 - D (j + 1))) * (1 / 2) else 0) := by
          rw [hS]
          simp only []
          rw [Finset.sum_Ioc_succ_top haj']
          rw [Finset.mul_sum]
          congr 1
          · apply Finset.sum_congr rfl
            intro i hi
            simp only [Finset.mem_Ioc] at hi
            split_ifs with hDi
            · have h1 : j + 1 - i = (j - i) + 1 := by omega
              rw [h1, pow_succ]
              ring
            · ring
          · split_ifs with hDi
            · simp
            · simp
        rw [hrec j haj' hjt', hsplit]
        -- Coefficient bound: (3^(q j))/2 * B j ≤ (3/2) * S j.
        have hcoef : (0 : ℚ) ≤ (3 : ℚ) ^ (q j) / 2 ∧ (3 : ℚ) ^ (q j) / 2 ≤ 3 / 2 := by
          constructor
          · positivity
          · have h3 : (3 : ℚ) ^ (q j) ≤ 3 := by
              calc (3 : ℚ) ^ (q j) ≤ 3 ^ 1 :=
                    pow_le_pow_right₀ (by norm_num) (hq j)
                _ = 3 := by norm_num
            linarith
        have hmain : (3 : ℚ) ^ (q j) / 2 * B j ≤ 3 / 2 * S j := by
          rcases le_or_gt (B j) 0 with hB | hB
          · have h1 : (3 : ℚ) ^ (q j) / 2 * B j ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hcoef.1 hB
            have h2 : (0 : ℚ) ≤ 3 / 2 * S j := by
              have := hS_nonneg j; positivity
            linarith
          · calc (3 : ℚ) ^ (q j) / 2 * B j ≤ 3 / 2 * B j :=
                  mul_le_mul_of_nonneg_right hcoef.2 hB.le
              _ ≤ 3 / 2 * S j :=
                  mul_le_mul_of_nonneg_left ihj (by norm_num)
        -- New-step payment bound.
        have hpay : (1 - (3 : ℚ) ^ (2 - D (j + 1))) / 2 ≤
            if 3 ≤ D (j + 1) then
              (1 - (3 : ℚ) ^ (2 - D (j + 1))) * (1 / 2) else 0 := by
          split_ifs with hDi
          · exact le_of_eq (by ring)
          · have hpow : (1 : ℚ) ≤ (3 : ℚ) ^ (2 - D (j + 1)) := by
              rw [← zpow_zero (3 : ℚ)]
              apply zpow_le_zpow_right₀ (by norm_num)
              omega
            linarith
        have heq : (3 ^ (q j) * B j + (1 - (3 : ℚ) ^ (2 - D (j + 1)))) / 2
            = (3 : ℚ) ^ (q j) / 2 * B j + (1 - (3 : ℚ) ^ (2 - D (j + 1))) / 2 := by
          ring
        rw [heq]
        linarith
  have hfin := key t hat le_rfl
  rw [hS] at hfin
  simp only [] at hfin
  rw [Finset.sum_filter]
  exact hfin

end CollatzConjecture.QBExcursionPositionBound
