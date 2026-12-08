import Collatz.Ledger.ShortcutLandingBudget

/-! # A correction budget forces a pointwise odd-count lower bound -/

namespace CollatzConjecture

open Finset Function

/-- A positive start below `2^H` visits an odd state by a clock strictly
below `H`, with no increase in height needed to reach that odd state. -/
theorem shortcut_odd_state_before_of_lt_two_pow {x H : ℕ} (hx : 0 < x) (hbound : x < 2 ^ H) :
    ∃ j < H, Odd (shortcutStep^[j] x) ∧ shortcutStep^[j] x ≤ x := by
  induction H generalizing x with
  | zero => simp at hbound; omega
  | succ H ih =>
    by_cases he : Even x
    · have hstep : 2 * shortcutStep x = x := by
        rw [shortcutStep, ite_eq_left he]
        rw [Nat.even_iff] at he
        omega
      rw [pow_succ] at hbound
      obtain ⟨j, hj, hjodd, hjle⟩ := ih (show 0 < shortcutStep x by omega)
        (show shortcutStep x < 2 ^ H by omega)
      refine ⟨j + 1, by omega, ?_, ?_⟩
      · simpa only [iterate_succ_apply] using hjodd
      · rw [iterate_succ_apply]
        exact hjle.trans (by omega)
    · exact ⟨0, by omega, by simpa using Nat.not_even_iff_odd.mp he, by simp⟩

/-- At an odd input `x`, the correction is at least `1/(3*x+1)`. -/
theorem shortcutLogCorrection_one_div_three_add_le_of_odd {x : ℕ} (hx : Odd x) :
    (1 : ℝ) / (3 * (x : ℝ) + 1) ≤ shortcutLogCorrection x := by
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx.pos
  let z : ℝ := 1 + 1 / (3 * (x : ℝ))
  have hz : 0 < z := by dsimp [z]; positivity
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at hlog
  have hrecip : 1 - z⁻¹ = 1 / (3 * (x : ℝ) + 1) := by
    dsimp [z]
    field_simp
    ring
  rw [shortcutLogCorrection, ite_eq_right (Nat.not_even_iff_odd.mpr hx)]
  change 1 / (3 * (x : ℝ) + 1) ≤ Real.log z
  linarith only [hlog, hrecip]

/-- Looking ahead by `H` clocks excludes all positive states at most `R`
when one odd departure below `R` already exceeds the correction budget. -/
theorem shortcut_endpoint_gt_of_small_correction_with_lookahead {n M H L R : ℕ} {τ : ℝ}
    (hn : 0 < n) (hR : R < 2 ^ H) (hclock : M + H ≤ L)
    (hbudget : shortcutPrefixCorrection L n ≤ τ) (hsmall : τ < 1 / (4 * (R : ℝ))) :
    R < shortcutStep^[M] n := by
  by_contra! hlow
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate M n
  have hy : 0 < shortcutStep^[M] n := hi ▸ iterate_collatzStep_pos hn i
  obtain ⟨j, hj, hodd, hle⟩ := shortcut_odd_state_before_of_lt_two_pow hy (hlow.trans_lt hR)
  have hhit : shortcutStep^[M + j] n = shortcutStep^[j] (shortcutStep^[M] n) := by
    rw [Nat.add_comm M j, iterate_add_apply]
  have hodd' : Odd (shortcutStep^[M + j] n) := by rw [hhit]; exact hodd
  have hlow' : shortcutStep^[M + j] n ≤ R := by rw [hhit]; exact hle.trans hlow
  have hlowR : (shortcutStep^[M + j] n : ℝ) ≤ R := by exact_mod_cast hlow'
  have hRone : (1 : ℝ) ≤ R := by exact_mod_cast hy.trans_le hlow
  have hcost : 1 / (4 * (R : ℝ)) ≤ shortcutLogCorrection (shortcutStep^[M + j] n) := by
    refine (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_).trans
      (shortcutLogCorrection_one_div_three_add_le_of_odd hodd')
    linarith only [hlowR, hRone]
  have hterm : shortcutLogCorrection (shortcutStep^[M + j] n) ≤ shortcutPrefixCorrection L n :=
    single_le_sum (f := fun j => shortcutLogCorrection (shortcutStep^[j] n))
      (fun j _ => shortcutLogCorrection_nonneg _) (mem_range.mpr (by omega))
  exact (not_lt_of_ge (hcost.trans (hterm.trans hbudget))) hsmall

/-- A physical endpoint lower bound and a correction upper bound give the
corresponding lower bound on the number of odd inputs. -/
theorem shortcut_oddCount_log_lower_of_height_correction {n M Y a : ℕ} {τ : ℝ}
    (hn : 0 < n) (hnY : n ≤ Y) (ha : 0 < a) (hheight : a ≤ shortcutStep^[M] n)
    (hbudget : shortcutPrefixCorrection M n ≤ τ) :
    (M : ℝ) * Real.log 2 + Real.log (a : ℝ) - Real.log (Y : ℝ) - τ ≤
      (shortcutOddCount M n : ℝ) * Real.log 3 := by
  have h := log_shortcutIterate_eq_parityDrift_add_correction hn M
  change Real.log (shortcutStep^[M] n : ℝ) = Real.log (n : ℝ) + shortcutParityDrift M n +
    shortcutPrefixCorrection M n at h
  simp only [shortcutParityDrift, shortcutSlope_eq_three_pow, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow] at h
  have hloga := Real.log_le_log (by exact_mod_cast ha : (0 : ℝ) < a)
    (by exact_mod_cast hheight : (a : ℝ) ≤ shortcutStep^[M] n)
  have hlogY := Real.log_le_log (by exact_mod_cast hn : (0 : ℝ) < n)
    (by exact_mod_cast hnY : (n : ℝ) ≤ Y)
  linarith only [h, hloga, hlogY, hbudget]

/-- The odd-count lower bound holds for every positive source in the
lookahead budget, without any distributional assumption. -/
theorem shortcut_oddCount_log_lower_of_budget_lookahead {n M H L R Y : ℕ} {τ : ℝ}
    (hn : 0 < n) (hnY : n ≤ Y) (hR : R < 2 ^ H) (hclock : M + H ≤ L)
    (hbudget : shortcutPrefixCorrection L n ≤ τ) (hsmall : τ < 1 / (4 * (R : ℝ))) :
    (M : ℝ) * Real.log 2 + Real.log ((R + 1 : ℕ) : ℝ) - Real.log (Y : ℝ) - τ ≤
      (shortcutOddCount M n : ℝ) * Real.log 3 := by
  have hheight := shortcut_endpoint_gt_of_small_correction_with_lookahead hn hR hclock hbudget hsmall
  have hm : M ≤ L := by omega
  have hsub : shortcutPrefixCorrection M n ≤ shortcutPrefixCorrection L n :=
    sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun j _ _ => shortcutLogCorrection_nonneg _)
  exact shortcut_oddCount_log_lower_of_height_correction hn hnY (by omega)
    (Nat.succ_le_of_lt hheight) (hsub.trans hbudget)

/-- On any positive integer shell, an explicit log threshold transfers a
physical odd-count tail bound to the finite small-correction count. -/
theorem shortcut_small_correction_shell_count_le_oddCount_tail {lo Y M H L R k : ℕ} {τ : ℝ}
    (hR : R < 2 ^ H) (hclock : M + H ≤ L) (hsmall : τ < 1 / (4 * (R : ℝ)))
    (hk : (k : ℝ) * Real.log 3 ≤
      (M : ℝ) * Real.log 2 + Real.log ((R + 1 : ℕ) : ℝ) - Real.log (Y : ℝ) - τ) :
    ((Ioc lo Y).filter (fun n => shortcutPrefixCorrection L n ≤ τ)).card ≤
      ((Ioc lo Y).filter (fun n => k ≤ shortcutOddCount M n)).card := by
  apply card_le_card
  intro n hn
  obtain ⟨hshell, hbudget⟩ := mem_filter.mp hn
  obtain ⟨hlo, hnY⟩ := mem_Ioc.mp hshell
  have hnpos : 0 < n := (Nat.zero_le lo).trans_lt hlo
  have hlog := shortcut_oddCount_log_lower_of_budget_lookahead hnpos hnY hR hclock hbudget hsmall
  have hcnt : (k : ℝ) ≤ shortcutOddCount M n :=
    le_of_mul_le_mul_right (hk.trans hlog) (Real.log_pos (by norm_num))
  exact mem_filter.mpr ⟨hshell, by exact_mod_cast hcnt⟩

end CollatzConjecture
