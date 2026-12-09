import Collatz.Ledger.ShortcutHeightCap
import Collatz.Ledger.ShortcutDriftRecords

/-! # Terminal structure of returns to a band below twice its floor -/

namespace CollatzConjecture

open Function

private theorem shortcut_eq_double_of_even {n : ℕ} (hn : Even n) :
    n = 2 * shortcutStep n := by
  have hmod := Nat.even_iff.mp hn
  simp only [shortcutStep, ite_eq_left hn]
  omega

private theorem twice_shortcut_eq_three_add_one_of_not_even {n : ℕ} (hn : ¬Even n) :
    2 * shortcutStep n = 3 * n + 1 := by
  have hmod : n % 2 ≠ 0 := fun h => hn (Nat.even_iff.mpr h)
  simp only [shortcutStep, ite_eq_right hn]
  omega

private theorem shortcut_not_even_of_survives_band {R n : ℕ}
    (hbound : n ≤ 2 * R) (hnext : R < shortcutStep n) : ¬Even n := by
  intro he
  have h := shortcut_eq_double_of_even he
  omega

/-- A run wholly in `(R,U]` has at most one shortcut step when `U ≤ 2R`. -/
theorem shortcut_clock_le_one_of_stays_in_narrow_band {R U h n : ℕ}
    (hU : U ≤ 2 * R) (hband : ∀ j ≤ h, R < shortcutStep^[j] n ∧ shortcutStep^[j] n ≤ U) :
    h ≤ 1 := by
  by_contra! hh
  have hx : R < n ∧ n ≤ U := by simpa using hband 0 (Nat.zero_le h)
  have hy : R < shortcutStep n ∧ shortcutStep n ≤ U := by simpa using hband 1 (by omega)
  have hz : R < shortcutStep (shortcutStep n) ∧ shortcutStep (shortcutStep n) ≤ U := by
    simpa [show 2 = 1 + 1 from rfl, iterate_succ_apply] using hband 2 (by omega)
  have ha := twice_shortcut_eq_three_add_one_of_not_even
    (shortcut_not_even_of_survives_band (hx.2.trans hU) hy.1)
  have hb := twice_shortcut_eq_three_add_one_of_not_even
    (shortcut_not_even_of_survives_band (hy.2.trans hU) hz.1)
  omega

/-- After a true exit from `R`, the first three steps include a crossing of
every cutoff at most `2R`. -/
theorem shortcut_crosses_narrow_band_by_three {R U n : ℕ}
    (hU : U ≤ 2 * R) (habove : ∀ j : ℕ, 0 < j → R < shortcutStep^[j] n) :
    ∃ j, 0 < j ∧ j ≤ 3 ∧ U < shortcutStep^[j] n := by
  by_contra! h
  have hshort : (2 : ℕ) ≤ 1 := shortcut_clock_le_one_of_stays_in_narrow_band
    (n := shortcutStep n) hU (fun j hj => by
      simp only [← iterate_succ_apply]
      exact ⟨habove (j + 1) (by omega), h (j + 1) (by omega) (by omega)⟩)
  omega

/-- After a late return to a narrow band, its final entry is a halving from
`(2R,2U]`. At most one step in the band remains before the prescribed end. -/
theorem shortcut_late_return_has_terminal_halving {R U h n : ℕ}
    (hU : U ≤ 2 * R) (hh : 3 < h) (hend : shortcutStep^[h] n ≤ U)
    (habove : ∀ j : ℕ, 0 < j → R < shortcutStep^[j] n) :
    ∃ i < h, h ≤ i + 2 ∧
      2 * R < shortcutStep^[i] n ∧ shortcutStep^[i] n ≤ 2 * U ∧
      shortcutStep^[i] n = 2 * shortcutStep^[i + 1] n ∧
      (∀ j, i < j → j ≤ h → shortcutStep^[j] n ≤ U) := by
  classical
  let s := (Finset.range h).filter (fun j => U < shortcutStep^[j] n)
  obtain ⟨j, _, hj, hpeak⟩ := shortcut_crosses_narrow_band_by_three hU habove
  have hne : s.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpeak⟩⟩
  let i := s.max' hne
  have hi := Finset.mem_filter.mp (Finset.max'_mem s hne)
  have hih : i < h := Finset.mem_range.mp hi.1
  have hiAbove : U < shortcutStep^[i] n := hi.2
  have htail (j) (hij : i < j) (hjh : j ≤ h) : shortcutStep^[j] n ≤ U := by
    rcases lt_or_eq_of_le hjh with hlt | rfl
    · by_contra! hbad
      have hmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hbad⟩
      exact (not_le_of_gt hij) (Finset.le_max' s j hmem)
    · exact hend
  have hdown : shortcutStep^[i] n = 2 * shortcutStep^[i + 1] n := by
    rw [iterate_succ_apply']
    by_cases he : Even (shortcutStep^[i] n)
    · exact shortcut_eq_double_of_even he
    · have hg := twice_shortcut_eq_three_add_one_of_not_even he
      have hh := htail (i + 1) (by omega) (by omega)
      rw [iterate_succ_apply'] at hh
      omega
  have hclock : h - (i + 1) ≤ 1 := shortcut_clock_le_one_of_stays_in_narrow_band
    (n := shortcutStep^[i + 1] n) hU (fun k hk => by
      rw [← iterate_add_apply]
      exact ⟨habove (k + (i + 1)) (by omega),
        htail (k + (i + 1)) (by omega) (by omega)⟩)
  have hlo := habove (i + 1) (by omega)
  have hup := htail (i + 1) (by omega) (by omega)
  exact ⟨i, hih, by omega, by omega, by omega, hdown, htail⟩

/-- The numbers of upward and downward crossings differ by the change of
the endpoint's indicator of lying above the cutoff. -/
theorem shortcut_crossing_counts_sub (n U h : ℕ) :
    (((Finset.range h).filter fun j =>
      shortcutStep^[j] n ≤ U ∧ U < shortcutStep^[j + 1] n).card : ℤ) -
    (((Finset.range h).filter fun j =>
      U < shortcutStep^[j] n ∧ shortcutStep^[j + 1] n ≤ U).card : ℤ) =
      (if U < shortcutStep^[h] n then 1 else 0) - (if U < n then 1 else 0) := by
  let v (j : ℕ) : ℤ := if U < shortcutStep^[j] n then 1 else 0
  have htel (m : ℕ) : (∑ j ∈ Finset.range m, (v (j + 1) - v j)) = v m - v 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      omega
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ j ∈ Finset.range h, (v (j + 1) - v j) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [← not_lt]
      by_cases h₀ : U < shortcutStep^[j] n <;>
        by_cases h₁ : U < shortcutStep^[j + 1] n <;>
        simp only [v, h₀, h₁, not_true_eq_false, not_false_eq_true,
          and_false, and_true, ite_true, ite_false, sub_self, sub_zero]
    _ = _ := by
      change _ = v h - v 0
      exact htel h

/-- For any true exit inside a block between drift minima, its cutoff lies
within the accumulated correction of the upper record's logarithmic height. -/
theorem ShortcutDriftRecords.lastExit_logCutoff_mem_correction_interval {n : ℕ}
    (D : ShortcutDriftRecords n) (hn : 0 < n) {i t R : ℕ}
    (ht : D.clock i < t) (hq : t < D.clock (i + 1))
    (hexit : shortcutStep^[t] n ≤ R) (hlast : ∀ j > t, R < shortcutStep^[j] n) :
    let q := D.clock (i + 1)
    let E := fun k => ∑ j ∈ Finset.range k, shortcutLogCorrection (shortcutStep^[j] n)
    Real.log (shortcutStep^[q] n : ℝ) - (E q - E (D.clock i)) ≤ Real.log (R : ℝ) ∧
      Real.log (R : ℝ) < Real.log (shortcutStep^[q] n : ℝ) := by
  let q := D.clock (i + 1)
  let E := fun k => ∑ j ∈ Finset.range k, shortcutLogCorrection (shortcutStep^[j] n)
  have hpos : 0 < shortcutStep^[t] n := by
    obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate t n
    exact hj ▸ iterate_collatzStep_pos hn j
  have htR : (0 : ℝ) < (shortcutStep^[t] n : ℝ) := by exact_mod_cast hpos
  have hR : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hpos.trans_le hexit
  have hlo := Real.log_le_log htR (show (shortcutStep^[t] n : ℝ) ≤ (R : ℝ) by exact_mod_cast hexit)
  have hhi := Real.log_lt_log hR
    (show (R : ℝ) < (shortcutStep^[q] n : ℝ) by exact_mod_cast hlast q hq)
  have hD := D.nextMinimum i t ht hq.ne
  have hE : E (D.clock i) ≤ E t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr ht.le)
      (fun j _ _ => shortcutLogCorrection_nonneg _)
  have htlog := log_shortcutIterate_eq_parityDrift_add_correction hn t
  have hqlog := log_shortcutIterate_eq_parityDrift_add_correction hn q
  change Real.log (shortcutStep^[t] n : ℝ) = _ + _ + E t at htlog
  change Real.log (shortcutStep^[q] n : ℝ) = _ + _ + E q at hqlog
  change Real.log (shortcutStep^[q] n : ℝ) - (E q - E (D.clock i)) ≤ Real.log (R : ℝ) ∧ _
  exact ⟨by linarith only [hD, hE, hlo, htlog, hqlog], hhi⟩

/-- Each noncritical true exit after the first drift record is covered by a
correction interval belonging to one block of consecutive drift records. -/
theorem ShortcutDriftRecords.exists_correction_interval_of_noncritical_lastExit {n : ℕ}
    (D : ShortcutDriftRecords n) (hn : 0 < n) {t R : ℕ} (ht : D.clock 0 ≤ t)
    (hbad : ¬ ∀ j > t, shortcutParityDrift t n < shortcutParityDrift j n)
    (hexit : shortcutStep^[t] n ≤ R) (hlast : ∀ j > t, R < shortcutStep^[j] n) :
    ∃ i, D.clock i < t ∧ t < D.clock (i + 1) ∧
      let q := D.clock (i + 1)
      let E := fun k => ∑ j ∈ Finset.range k, shortcutLogCorrection (shortcutStep^[j] n)
      Real.log (shortcutStep^[q] n : ℝ) - (E q - E (D.clock i)) ≤ Real.log (R : ℝ) ∧
        Real.log (R : ℝ) < Real.log (shortcutStep^[q] n : ℝ) := by
  have hgrow (k : ℕ) : k ≤ D.clock k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (D.increasing (Nat.lt_succ_self k)))
  have hnext : ∃ k, t < D.clock k := ⟨t + 1, (Nat.lt_succ_self t).trans_le (hgrow (t + 1))⟩
  let k := Nat.find hnext
  have hk : t < D.clock k := Nat.find_spec hnext
  have hkpos : 0 < k := by
    by_contra! hzero
    have hk0 : k = 0 := by omega
    exact (not_lt_of_ge ht) (hk0 ▸ hk)
  let i := k - 1
  have hki : i + 1 = k := Nat.sub_add_cancel hkpos
  have hi : D.clock i ≤ t := by
    by_contra! hbad
    have hm := Nat.find_min' hnext (m := i) hbad
    omega
  have hit : D.clock i < t := by
    refine lt_of_le_of_ne hi ?_
    intro he
    exact hbad (he ▸ D.minimum i)
  have htq : t < D.clock (i + 1) := by simpa only [hki] using hk
  exact ⟨i, hit, htq, D.lastExit_logCutoff_mem_correction_interval hn hit htq hexit hlast⟩

#print axioms shortcut_clock_le_one_of_stays_in_narrow_band
#print axioms shortcut_crosses_narrow_band_by_three
#print axioms shortcut_late_return_has_terminal_halving
#print axioms shortcut_crossing_counts_sub
#print axioms ShortcutDriftRecords.lastExit_logCutoff_mem_correction_interval
#print axioms ShortcutDriftRecords.exists_correction_interval_of_noncritical_lastExit

end CollatzConjecture
