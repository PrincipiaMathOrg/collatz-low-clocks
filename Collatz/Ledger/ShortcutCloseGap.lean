import Collatz.Ledger.ShortcutBlockTransport
import Collatz.Ledger.ShortcutDriftRecords

/-! # Reciprocal budget for an expanding shortcut block -/

namespace CollatzConjecture

open Function

/-- The reciprocal of the homogeneous shortcut multiplier. -/
noncomputable def shortcutInverseSlope (h x : ℕ) : ℝ :=
  (2 : ℝ)^h / (shortcutSlope h x : ℝ)

private theorem shortcutInverseSlope_nonneg (h x : ℕ) : 0 ≤ shortcutInverseSlope h x := by
  unfold shortcutInverseSlope
  positivity

/-- The height (4x+1) assigns the same normalized correction to both
parities. Its normalized increment at a clock is exactly the inverse slope. -/
theorem shortcutNormalizedShiftedHeight_eq_sum (x h : ℕ) :
    shortcutInverseSlope h x * (4 * (shortcutStep^[h] x : ℝ) + 1) =
      4 * (x : ℝ) + 1 + ∑ j ∈ Finset.range h, shortcutInverseSlope j x := by
  induction h with
  | zero => simp [shortcutInverseSlope, shortcutSlope]
  | succ h ih =>
    let v := shortcutStep^[h] x
    let p : ℕ := if Even v then 1 else 3
    have hp : (0 : ℝ) < p := by
      dsimp only [p]
      split <;> norm_num
    have hnext : (shortcutStep^[h + 1] x) = shortcutStep v := iterate_succ_apply' _ _ _
    have hstep : 2 * (4 * (shortcutStep v : ℝ) + 1) = (p : ℝ) * (4 * (v : ℝ) + 2) := by
      have hn : 2 * (4 * shortcutStep v + 1) = p * (4 * v + 2) := by
        by_cases he : Even v
        · simp only [shortcutStep, p, ite_eq_left he, one_mul]
          rw [Nat.even_iff] at he
          omega
        · simp only [shortcutStep, p, ite_eq_right he]
          rw [Nat.even_iff] at he
          omega
      exact_mod_cast hn
    have hs : shortcutInverseSlope (h + 1) x =
        shortcutInverseSlope h x * 2 / (p : ℝ) := by
      have hp' : shortcutSlope 1 v = p := by simp [shortcutSlope, p]
      rw [shortcutInverseSlope, shortcutSlope_add h 1 x, hp', pow_succ, Nat.cast_mul,
        shortcutInverseSlope]
      ring
    rw [hnext, Finset.sum_range_succ, ← add_assoc, ← ih, hs]
    change shortcutInverseSlope h x * 2 / (p : ℝ) * (4 * (shortcutStep v : ℝ) + 1) =
      shortcutInverseSlope h x * (4 * (v : ℝ) + 1) + shortcutInverseSlope h x
    calc
      _ = shortcutInverseSlope h x * (2 * (4 * (shortcutStep v : ℝ) + 1)) / (p : ℝ) := by ring
      _ = _ := by
        rw [hstep]
        apply (div_eq_iff hp.ne').2
        ring

/-- On an expanding block, the endpoint's gain bounds the reciprocal height
sum of every input, including the even inputs. -/
theorem shortcutReciprocalBudget_of_slope_ge {x h : ℕ} (hs : 2^h ≤ shortcutSlope h x) :
    (4 * (x : ℝ) + 1) * (∑ j ∈ Finset.range h, 1 / (4 * (shortcutStep^[j] x : ℝ) + 1)) ≤
      4 * ((shortcutStep^[h] x : ℝ) - x) := by
  have hunit : shortcutInverseSlope h x ≤ 1 := by
    apply (div_le_iff₀ (by exact_mod_cast shortcutSlope_pos h x)).2
    simpa using (show (2 : ℝ)^h ≤ shortcutSlope h x by exact_mod_cast hs)
  calc
    _ = ∑ j ∈ Finset.range h, (4 * (x : ℝ) + 1) / (4 * (shortcutStep^[j] x : ℝ) + 1) := by
      rw [Finset.mul_sum]
      simp only [mul_one_div]
    _ ≤ ∑ j ∈ Finset.range h, shortcutInverseSlope j x := by
      apply Finset.sum_le_sum
      intro j _
      apply (div_le_iff₀ (by positivity)).2
      rw [shortcutNormalizedShiftedHeight_eq_sum]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => shortcutInverseSlope_nonneg k x)
    _ = shortcutInverseSlope h x * (4 * (shortcutStep^[h] x : ℝ) + 1) -
        (4 * (x : ℝ) + 1) := by linarith [shortcutNormalizedShiftedHeight_eq_sum x h]
    _ ≤ _ := by
      have hb := mul_le_mul_of_nonneg_right hunit
        (show 0 ≤ 4 * (shortcutStep^[h] x : ℝ) + 1 by positivity)
      linarith

/-- Close expanding endpoints bound the number of inputs below any height.
Inputs above that height can occur without a separate bound on the peak. -/
theorem shortcutLowCount_le_of_slope_ge {x h : ℕ} (hs : 2^h ≤ shortcutSlope h x) (P : ℕ) :
    (4 * (x : ℝ) + 1) *
      (((Finset.range h).filter fun j => shortcutStep^[j] x ≤ P).card : ℝ) ≤
      4 * ((shortcutStep^[h] x : ℝ) - x) * (4 * (P : ℝ) + 1) := by
  let I := (Finset.range h).filter fun j => shortcutStep^[j] x ≤ P
  let W (j : ℕ) := 1 / (4 * (shortcutStep^[j] x : ℝ) + 1)
  have hcount : (I.card : ℝ) / (4 * (P : ℝ) + 1) ≤ ∑ j ∈ Finset.range h, W j := by
    calc
      _ = ∑ _j ∈ I, 1 / (4 * (P : ℝ) + 1) := by simp [div_eq_mul_inv]
      _ ≤ ∑ j ∈ I, W j := by
        apply Finset.sum_le_sum
        intro j hj
        have hP := (Finset.mem_filter.mp hj).2
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by gcongr)
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro j _ _
        dsimp only [W]
        positivity
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (P : ℝ) + 1)).1
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hcount (by positivity)).trans
    (shortcutReciprocalBudget_of_slope_ge hs)

/-- Integrality forces an expanding block with a small height gain to have
a large dyadic time denominator. -/
theorem shortcutStart_le_pow_mul_gain_of_slope_gt {x h : ℕ} (hs : 2^h < shortcutSlope h x) :
    (x : ℝ) ≤ (2 : ℝ)^h * ((shortcutStep^[h] x : ℝ) - x) := by
  have hS : (2 : ℝ)^h + 1 ≤ shortcutSlope h x := by exact_mod_cast Nat.succ_le_of_lt hs
  have he : (shortcutSlope h x : ℝ) * x ≤ (2 : ℝ)^h * shortcutStep^[h] x := by
    exact_mod_cast shortcutSlope_mul_le_shortcutIterate h x
  have hsx := mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg x : (0 : ℝ) ≤ x)
  nlinarith only [hsx, he]

/-- The low-visit bound applies to actual consecutive drift records on an
escaping orbit. It has no hypothesis about the heights above the threshold. -/
theorem ShortcutDriftRecords.lowCount_mul_le_heightGap {n : ℕ}
    (R : ShortcutDriftRecords n) (i P : ℕ) :
    let t := R.clock i
    let s := R.clock (i + 1)
    let x := shortcutStep^[t] n
    let y := shortcutStep^[s] n
    (4 * (x : ℝ) + 1) *
      (((Finset.range (s - t)).filter fun j => shortcutStep^[j] x ≤ P).card : ℝ) ≤
      4 * ((y : ℝ) - x) * (4 * (P : ℝ) + 1) := by
  dsimp only
  let t := R.clock i
  let s := R.clock (i + 1)
  let x := shortcutStep^[t] n
  have hts : t ≤ s := (R.increasing (Nat.lt_succ_self i)).le
  have hdy : shortcutStep^[s - t] x = shortcutStep^[s] n := by
    dsimp only [x]
    rw [← iterate_add_apply, Nat.sub_add_cancel hts]
  have hs : (2 : ℕ)^(s - t) ≤ shortcutSlope (s - t) x := by
    by_contra! h
    have hpos : (0 : ℝ) < shortcutSlope (s - t) x := by
      exact_mod_cast shortcutSlope_pos (s - t) x
    have hlt : (shortcutSlope (s - t) x : ℝ) < (2 : ℝ)^(s - t) := by exact_mod_cast h
    have hlog := Real.log_lt_log hpos hlt
    rw [Real.log_pow] at hlog
    have hdrift := (shortcutDrift_block_of_records R i).1
    change 0 < shortcutParityDrift (s - t) x at hdrift
    unfold shortcutParityDrift at hdrift
    linarith
  have hb := shortcutLowCount_le_of_slope_ge hs P
  rwa [hdy] at hb

end CollatzConjecture
