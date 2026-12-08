import Collatz.Ledger.MixedResiduesMore

/-!
# The actual basin-one phase mark

The correction is accumulated up to the first shortcut visit to one.
The mark is constant on the complementary basin. Its one-step defect
is an explicit summable correction.
-/

namespace CollatzConjecture

open Function
open scoped Classical

/-- The shortcut orbit visits one. -/
def ShortcutReachesOne (n : ℕ) : Prop :=
  ∃ k, shortcutStep^[k] n = 1

theorem shortcutReachesOne_one : ShortcutReachesOne 1 :=
  ⟨0, rfl⟩

theorem shortcutReachesOne_two : ShortcutReachesOne 2 := by
  exact ⟨1, by norm_num [shortcutStep]⟩

/-- Visiting one is invariant under a shortcut step, including at one itself. -/
theorem shortcutReachesOne_step_iff (n : ℕ) :
    ShortcutReachesOne (shortcutStep n) ↔ ShortcutReachesOne n := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by simpa only [iterate_succ_apply] using hk⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      have hn : n = 1 := hk
      subst n
      have he : shortcutStep 1 = 2 := by norm_num [shortcutStep]
      rw [he]
      exact shortcutReachesOne_two
    | succ k => exact ⟨k, by simpa only [iterate_succ_apply] using hk⟩

/-- The first shortcut visit to one, and zero on the complementary basin. -/
noncomputable def shortcutFirstOne (n : ℕ) : ℕ := by
  classical
  exact if h : ShortcutReachesOne n then Nat.find h else 0

theorem shortcutFirstOne_eq_find {n : ℕ} (h : ShortcutReachesOne n) :
    shortcutFirstOne n = Nat.find h := by
  classical
  simp [shortcutFirstOne, h]

theorem shortcutFirstOne_one : shortcutFirstOne 1 = 0 := by
  rw [shortcutFirstOne_eq_find shortcutReachesOne_one]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' shortcutReachesOne_one (show shortcutStep^[0] 1 = 1 by rfl))

theorem shortcutFirstOne_step {n : ℕ} (h : ShortcutReachesOne n) (hn : n ≠ 1) :
    shortcutFirstOne n = shortcutFirstOne (shortcutStep n) + 1 := by
  have h' := (shortcutReachesOne_step_iff n).mpr h
  rw [shortcutFirstOne_eq_find h, shortcutFirstOne_eq_find h']
  have hpos : 0 < Nat.find h := by
    by_contra! hle
    have hz : Nat.find h = 0 := by omega
    have he := Nat.find_spec h
    rw [hz, iterate_zero_apply] at he
    exact hn he
  apply le_antisymm
  · apply Nat.find_min' h
    rw [iterate_succ_apply]
    exact Nat.find_spec h'
  · have he : shortcutStep^[Nat.find h - 1] (shortcutStep n) = 1 := by
      have heq : (Nat.find h - 1).succ = Nat.find h := by omega
      rw [← iterate_succ_apply, heq]
      exact Nat.find_spec h
    have hle := Nat.find_min' h' he
    omega

/-- Natural-log correction of one shortcut input. -/
noncomputable def shortcutLogCorrection (n : ℕ) : ℝ :=
  if Even n then 0 else Real.log (1 + 1 / (3 * (n : ℝ)))

theorem shortcutLogCorrection_nonneg (n : ℕ) : 0 ≤ shortcutLogCorrection n := by
  unfold shortcutLogCorrection
  split
  · exact le_rfl
  · apply Real.log_nonneg
    have h : 0 ≤ (1 : ℝ) / (3 * (n : ℝ)) := by positivity
    linarith

theorem shortcutLogCorrection_le (n : ℕ) : shortcutLogCorrection n ≤ 1 / (3 * (n : ℝ)) := by
  unfold shortcutLogCorrection
  split
  · positivity
  · have h := Real.log_le_sub_one_of_pos
      (show 0 < (1 : ℝ) + 1 / (3 * (n : ℝ)) by positivity)
    linarith

/-- Sum of the corrections at the inputs preceding the first visit to one. -/
noncomputable def basinPhaseCorrection (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (shortcutFirstOne n), shortcutLogCorrection (shortcutStep^[j] n)

theorem basinPhaseCorrection_nonneg (n : ℕ) : 0 ≤ basinPhaseCorrection n :=
  Finset.sum_nonneg (fun _ _ => shortcutLogCorrection_nonneg _)

theorem basinPhaseCorrection_one : basinPhaseCorrection 1 = 0 := by
  simp [basinPhaseCorrection, shortcutFirstOne_one]

theorem basinPhaseCorrection_step {n : ℕ} (h : ShortcutReachesOne n) (hn : n ≠ 1) :
    basinPhaseCorrection n =
      basinPhaseCorrection (shortcutStep n) + shortcutLogCorrection n := by
  conv_lhs =>
    rw [basinPhaseCorrection, shortcutFirstOne_step h hn, Finset.sum_range_succ']
  simp only [iterate_succ_apply, iterate_zero_apply, basinPhaseCorrection]

theorem basinPhaseCorrection_two : basinPhaseCorrection 2 = 0 := by
  rw [basinPhaseCorrection_step shortcutReachesOne_two (by decide),
    show shortcutStep 2 = 1 by norm_num [shortcutStep], basinPhaseCorrection_one]
  norm_num [shortcutLogCorrection]

/-- The scalar mark of the bounded phase test, expressed without a clipping operation. -/
noncomputable def basinPhaseMark (p : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if ShortcutReachesOne n then (1 - p) * basinPhaseCorrection n else p

theorem basinPhaseMark_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (n : ℕ) :
    0 ≤ basinPhaseMark p n := by
  classical
  rw [basinPhaseMark]
  split_ifs
  · exact mul_nonneg (sub_nonneg.mpr hp₁) (basinPhaseCorrection_nonneg n)
  · exact hp₀

theorem basinPhaseMark_eq_of_not_reaches {p : ℝ} {n : ℕ} (h : ¬ShortcutReachesOne n) :
    basinPhaseMark p n = p := by
  classical
  simp [basinPhaseMark, h]

/-- The external four-thirds estimate enters only as a hypothesis of this bound. -/
theorem basinPhaseMark_le_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hbound : ∀ n, ShortcutReachesOne n → basinPhaseCorrection n ≤ Real.log (4 / 3 : ℝ))
    (n : ℕ) : basinPhaseMark p n ≤ 1 := by
  classical
  rw [basinPhaseMark]
  split_ifs with h
  · have hlog := Real.log_le_sub_one_of_pos (show 0 < (4 / 3 : ℝ) by norm_num)
    calc
      _ ≤ 1 * basinPhaseCorrection n :=
        mul_le_mul_of_nonneg_right (by linarith) (basinPhaseCorrection_nonneg n)
      _ ≤ 1 := by linarith [hbound n h]
  · exact hp₁

/-- The phase mark loses precisely the first correction on its nonterminal good inputs. -/
theorem basinPhaseMark_step_defect (p : ℝ) (n : ℕ) :
    basinPhaseMark p n - basinPhaseMark p (shortcutStep n) =
      if ShortcutReachesOne n ∧ n ≠ 1 then (1 - p) * shortcutLogCorrection n else 0 := by
  classical
  by_cases h : ShortcutReachesOne n
  · have ht := (shortcutReachesOne_step_iff n).mpr h
    by_cases hn : n = 1
    · subst n
      simp [basinPhaseMark, shortcutReachesOne_one, shortcutReachesOne_two,
        show shortcutStep 1 = 2 by norm_num [shortcutStep],
        basinPhaseCorrection_one, basinPhaseCorrection_two]
    · simp only [basinPhaseMark, ite_eq_left h, ite_eq_left ht, ite_eq_left (And.intro h hn)]
      rw [basinPhaseCorrection_step h hn]
      ring
  · have ht : ¬ShortcutReachesOne (shortcutStep n) :=
      fun hs => h ((shortcutReachesOne_step_iff n).mp hs)
    simp [basinPhaseMark, h, ht]

/-- The basin phase mark is invariant under doubling. -/
theorem basinPhaseMark_double (p : ℝ) (n : ℕ) : basinPhaseMark p (2 * n) = basinPhaseMark p n := by
  have he : Even (2 * n) := ⟨n, by omega⟩
  have ht : shortcutStep (2 * n) = n := by rw [shortcutStep, ite_eq_left he]; omega
  have h : basinPhaseMark p (2 * n) - basinPhaseMark p n = 0 := by
    simpa [ht, shortcutLogCorrection, he] using basinPhaseMark_step_defect p (2 * n)
  exact sub_eq_zero.mp h

/-- The harmonic one-step defect is summable without a terminal distribution estimate. -/
theorem summable_basinPhaseMark_step_defect {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    Summable (fun n : ℕ => (basinPhaseMark p n - basinPhaseMark p (shortcutStep n)) / (n : ℝ)) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  · intro n
    apply div_nonneg _ (by positivity)
    rw [basinPhaseMark_step_defect]
    split
    · exact mul_nonneg (sub_nonneg.mpr hp₁) (shortcutLogCorrection_nonneg n)
    · exact le_rfl
  · intro n
    by_cases hn : n = 0
    · simp [hn]
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hd : basinPhaseMark p n - basinPhaseMark p (shortcutStep n) ≤ 1 / (3 * (n : ℝ)) := by
      rw [basinPhaseMark_step_defect]
      split
      · calc
          _ ≤ 1 * shortcutLogCorrection n :=
            mul_le_mul_of_nonneg_right (by linarith) (shortcutLogCorrection_nonneg n)
          _ ≤ _ := by simpa using shortcutLogCorrection_le n
      · positivity
    calc
      _ ≤ (1 / (3 * (n : ℝ))) / (n : ℝ) := div_le_div_of_nonneg_right hd (by positivity)
      _ ≤ _ := by
        rw [div_div]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

#print axioms shortcutReachesOne_one
#print axioms shortcutReachesOne_two
#print axioms shortcutReachesOne_step_iff
#print axioms shortcutFirstOne_eq_find
#print axioms shortcutFirstOne_one
#print axioms shortcutFirstOne_step
#print axioms shortcutLogCorrection_nonneg
#print axioms shortcutLogCorrection_le
#print axioms basinPhaseCorrection_nonneg
#print axioms basinPhaseCorrection_one
#print axioms basinPhaseCorrection_step
#print axioms basinPhaseCorrection_two
#print axioms basinPhaseMark_nonneg
#print axioms basinPhaseMark_eq_of_not_reaches
#print axioms basinPhaseMark_le_one
#print axioms basinPhaseMark_step_defect
#print axioms basinPhaseMark_double
#print axioms summable_basinPhaseMark_step_defect

end CollatzConjecture
