import Collatz.Community.Ledger.UpperFirstDepthZeroRows

/-! # `upperFirst_depthZero`: the three row comparisons as exact label equivalences

`UpperFirstDepthZeroRows.rows_of_jointBranch` puts every base of `JointBranch 0 0` in row A
(`b = 4t + 1`), row B (`b = 4t + 3`) or row C (`b = 8t + 3`), with `t` odd. Here each row's
tripling comparison is rewritten as an equivalence of two labels:

* (A) `P (4t+1) ↔ P t`, `9(4t+1) - 1 = 4(9t+2)`, so the comparison is `P t ↔ P (9t+2)`;
* (B) `T^2 (4t+3) = 9t+8`, so the comparison is `P (9t+8) ↔ P (27t+20)`, `27t+20 = 3(9t+8) - 4`;
* (C) `T^3 (8t+3) = 9t+4`, so the comparison is `P (9t+4) ↔ P (27t+10)`, `27t+10 = 3(9t+4) - 2`.

`branchStep_of_rows` then proves `BranchStep 0 0` from the three label comparisons, each
assumed under the full hypotheses of `BranchStep` (including the induction hypothesis
`TriplingAgreementBelowWith`). Rows A and B are clock `g = 2`; row C is clock `g = 3`. -/

namespace CollatzConjecture.UpperFirstDepthZeroComparisons
open Function Routes.TriplingDescent

private theorem step_eval (n : ℕ) :
    shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  unfold shortcutStep
  split_ifs <;> simp_all [Nat.even_iff]

private theorem label_iterate {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) :
    ∀ (n x : ℕ), P x ↔ P (shortcutStep^[n] x) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro x; rw [iterate_succ_apply']; exact (ih x).trans (hp _)

/-- Row A: `P (4t+1) ↔ P t` for odd `t`, `9(4t+1) - 1 = 4(9t+2)`, and the comparison at
`4t+1` is `P t ↔ P (9t+2)`. -/
theorem rowA_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) {t : ℕ} (ht : Odd t) :
    (P (4 * t + 1) ↔ P t) ∧ 9 * (4 * t + 1) - 1 = 4 * (9 * t + 2) ∧
      ((P (4 * t + 1) ↔ P (9 * (4 * t + 1) - 1)) ↔ (P t ↔ P (9 * t + 2))) := by
  obtain ⟨k, rfl⟩ := ht
  have s1 : shortcutStep (4 * (2 * k + 1) + 1) = 12 * k + 8 := by
    rw [step_eval, if_neg (by omega)]; omega
  have s2 : shortcutStep (12 * k + 8) = 6 * k + 4 := by rw [step_eval, if_pos (by omega)]; omega
  have s3 : shortcutStep (6 * k + 4) = 3 * k + 2 := by rw [step_eval, if_pos (by omega)]; omega
  have q1 : shortcutStep (2 * k + 1) = 3 * k + 2 := by rw [step_eval, if_neg (by omega)]; omega
  have hl : P (4 * (2 * k + 1) + 1) ↔ P (2 * k + 1) := by
    have e : shortcutStep^[3] (4 * (2 * k + 1) + 1) = 3 * k + 2 := by
      simp only [iterate_succ, iterate_zero, comp_apply, id]; rw [s1, s2, s3]
    rw [label_iterate hp 3 (4 * (2 * k + 1) + 1), e, hp (2 * k + 1), q1]
  have he : 9 * (4 * (2 * k + 1) + 1) - 1 = 4 * (9 * (2 * k + 1) + 2) := by omega
  have hr : P (9 * (4 * (2 * k + 1) + 1) - 1) ↔ P (9 * (2 * k + 1) + 2) := by
    have r1 : shortcutStep (4 * (9 * (2 * k + 1) + 2)) = 2 * (9 * (2 * k + 1) + 2) := by
      rw [step_eval, if_pos (by omega)]; omega
    have r2 : shortcutStep (2 * (9 * (2 * k + 1) + 2)) = 9 * (2 * k + 1) + 2 := by
      rw [step_eval, if_pos (by omega)]; omega
    have e : shortcutStep^[2] (4 * (9 * (2 * k + 1) + 2)) = 9 * (2 * k + 1) + 2 := by
      simp only [iterate_succ, iterate_zero, comp_apply, id]; rw [r1, r2]
    rw [he, label_iterate hp 2 (4 * (9 * (2 * k + 1) + 2)), e]
  refine ⟨hl, he, ?_⟩
  rw [hl, hr]

/-- Row B: `T^2 (4t+3) = 9t+8`, `T^2 (9(4t+3) - 1) = 27t+20`, and the comparison at `4t+3`
is `P (9t+8) ↔ P (27t+20)`. -/
theorem rowB_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ) :
    shortcutStep^[2] (4 * t + 3) = 9 * t + 8 ∧
      shortcutStep^[2] (9 * (4 * t + 3) - 1) = 27 * t + 20 ∧ 27 * t + 20 = 3 * (9 * t + 8) - 4 ∧
      ((P (4 * t + 3) ↔ P (9 * (4 * t + 3) - 1)) ↔ (P (9 * t + 8) ↔ P (27 * t + 20))) := by
  have s1 : shortcutStep (4 * t + 3) = 6 * t + 5 := by rw [step_eval, if_neg (by omega)]; omega
  have s2 : shortcutStep (6 * t + 5) = 9 * t + 8 := by rw [step_eval, if_neg (by omega)]; omega
  have r1 : shortcutStep (9 * (4 * t + 3) - 1) = 18 * t + 13 := by
    rw [step_eval, if_pos (by omega)]; omega
  have r2 : shortcutStep (18 * t + 13) = 27 * t + 20 := by rw [step_eval, if_neg (by omega)]; omega
  have hl : shortcutStep^[2] (4 * t + 3) = 9 * t + 8 := by
    simp only [iterate_succ, iterate_zero, comp_apply, id]; rw [s1, s2]
  have hr : shortcutStep^[2] (9 * (4 * t + 3) - 1) = 27 * t + 20 := by
    simp only [iterate_succ, iterate_zero, comp_apply, id]; rw [r1, r2]
  refine ⟨hl, hr, by omega, ?_⟩
  rw [label_iterate hp 2 (4 * t + 3), hl, label_iterate hp 2 (9 * (4 * t + 3) - 1), hr]

/-- Row C: `T^3 (8t+3) = 9t+4`, `T^3 (9(8t+3) - 1) = 27t+10`, and the comparison at `8t+3`
is `P (9t+4) ↔ P (27t+10)`. -/
theorem rowC_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ) :
    shortcutStep^[3] (8 * t + 3) = 9 * t + 4 ∧
      shortcutStep^[3] (9 * (8 * t + 3) - 1) = 27 * t + 10 ∧ 27 * t + 10 = 3 * (9 * t + 4) - 2 ∧
      ((P (8 * t + 3) ↔ P (9 * (8 * t + 3) - 1)) ↔ (P (9 * t + 4) ↔ P (27 * t + 10))) := by
  have s1 : shortcutStep (8 * t + 3) = 12 * t + 5 := by rw [step_eval, if_neg (by omega)]; omega
  have s2 : shortcutStep (12 * t + 5) = 18 * t + 8 := by rw [step_eval, if_neg (by omega)]; omega
  have s3 : shortcutStep (18 * t + 8) = 9 * t + 4 := by rw [step_eval, if_pos (by omega)]; omega
  have r1 : shortcutStep (9 * (8 * t + 3) - 1) = 36 * t + 13 := by
    rw [step_eval, if_pos (by omega)]; omega
  have r2 : shortcutStep (36 * t + 13) = 54 * t + 20 := by rw [step_eval, if_neg (by omega)]; omega
  have r3 : shortcutStep (54 * t + 20) = 27 * t + 10 := by rw [step_eval, if_pos (by omega)]; omega
  have hl : shortcutStep^[3] (8 * t + 3) = 9 * t + 4 := by
    simp only [iterate_succ, iterate_zero, comp_apply, id]; rw [s1, s2, s3]
  have hr : shortcutStep^[3] (9 * (8 * t + 3) - 1) = 27 * t + 10 := by
    simp only [iterate_succ, iterate_zero, comp_apply, id]; rw [r1, r2, r3]
  refine ⟨hl, hr, by omega, ?_⟩
  rw [label_iterate hp 3 (8 * t + 3), hl, label_iterate hp 3 (9 * (8 * t + 3) - 1), hr]

private theorem stepLabel (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

/-- `BranchStep 0 0` follows from the three row label comparisons, each assumed under the full
hypotheses of `BranchStep` at the parent `b`. -/
theorem branchStep_of_rows
    (hA : ∀ b t : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      TriplingJointReturnRemaining b → JointBranch 0 0 b →
      TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne b →
      b = 4 * t + 1 → Odd t → (ReachesOne t ↔ ReachesOne (9 * t + 2)))
    (hB : ∀ b t : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      TriplingJointReturnRemaining b → JointBranch 0 0 b →
      TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne b →
      b = 4 * t + 3 → Odd t → (ReachesOne (9 * t + 8) ↔ ReachesOne (27 * t + 20)))
    (hC : ∀ b t : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      TriplingJointReturnRemaining b → JointBranch 0 0 b →
      TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne b →
      b = 8 * t + 3 → Odd t → (ReachesOne (9 * t + 4) ↔ ReachesOne (27 * t + 10))) :
    BranchStep 0 0 := by
  intro b hb h9 hcov hrem hjb hbelow
  rcases UpperFirstDepthZeroRows.rows_of_jointBranch hjb with
    ⟨-, t, v, ht, -, hbt, -, -⟩ | ⟨-, t, v, ht, -, hbt, -, -⟩ | ⟨-, t, v, ht, -, hbt, -, -⟩
  · have key := hA b t hb h9 hcov hrem hjb hbelow (by omega) ht
    rw [show b = 4 * t + 1 by omega]
    exact (rowA_label stepLabel ht).2.2.mpr key
  · have key := hB b t hb h9 hcov hrem hjb hbelow (by omega) ht
    rw [show b = 4 * t + 3 by omega]
    exact (rowB_label stepLabel t).2.2.2.mpr key
  · have key := hC b t hb h9 hcov hrem hjb hbelow (by omega) ht
    rw [show b = 8 * t + 3 by omega]
    exact (rowC_label stepLabel t).2.2.2.mpr key

end CollatzConjecture.UpperFirstDepthZeroComparisons
