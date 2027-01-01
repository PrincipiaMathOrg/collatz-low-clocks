import Mathlib

/-!
# Crandall's product identity and the harmonic-mean bound on shortcut Collatz cycles

Let `x > 0` with `T^[k] x = x` (shortcut map `T`) and the `k` orbit points `T^[j] x`, `j < k`,
distinct. Let `O` be the set of odd orbit points, `m = #O`, `Λ = k log 2 - m log 3`. Then

* `crandall`: `Λ = ∑_{n ∈ O} log (1 + 1/(3n))` (exact, from `∏ T(y)/y = 1` around the cycle);
* `three_lambda_le`: `3 Λ ≤ ∑_{n ∈ O} 1/n`;
* `harmonic_le`: if `m > 0` and `Λ > 0`, then `m / ∑_{n ∈ O} 1/n ≤ m / (3Λ)`: the harmonic mean
  of the odd cycle elements is at most `m / (3Λ)` (note n-328a97121e).
-/

namespace CollatzConjecture.CrandallHarmonicCycle

open Finset Real

def shortcutStep (n : ℕ) : ℕ := if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

/-- The odd orbit points of the first `k` steps. -/
def oddSet (x k : ℕ) : Finset ℕ :=
  ((range k).filter (fun j => (shortcutStep^[j] x) % 2 = 1)).image (fun j => shortcutStep^[j] x)

theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < shortcutStep n := by
  unfold shortcutStep; split_ifs with h <;> omega

theorem iter_pos {x : ℕ} (hx : 0 < x) (j : ℕ) : 0 < shortcutStep^[j] x := by
  induction j with
  | zero => simpa
  | succ j ih => rw [Function.iterate_succ_apply']; exact step_pos ih

/-- One step of `log`. -/
theorem log_step {n : ℕ} (hn : 0 < n) :
    Real.log (shortcutStep n : ℝ) = Real.log n +
      (if n % 2 = 1 then Real.log 3 - Real.log 2 + Real.log (1 + 1 / (3 * (n : ℝ)))
       else -Real.log 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold shortcutStep
  split_ifs with h
  · have h2 : 2 * ((3 * n + 1) / 2) = 3 * n + 1 := by omega
    have hc : (((3 * n + 1) / 2 : ℕ) : ℝ) = 3 * (n : ℝ) * (1 + 1 / (3 * n)) / 2 := by
      have : (2 : ℝ) * (((3 * n + 1) / 2 : ℕ) : ℝ) = 3 * n + 1 := by exact_mod_cast h2
      field_simp; linarith
    have hpos : (0 : ℝ) < 1 + 1 / (3 * n) := by positivity
    rw [hc, Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) hpos.ne',
      Real.log_mul (by norm_num) hn'.ne']
    ring
  · have h2 : 2 * (n / 2) = n := by omega
    have hc : ((n / 2 : ℕ) : ℝ) = (n : ℝ) / 2 := by
      have : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = n := by exact_mod_cast h2
      linarith
    rw [hc, Real.log_div hn'.ne' (by norm_num)]
    ring

/-- Crandall's identity, summed over the odd step indices. -/
theorem crandall_indices {x k : ℕ} (hx : 0 < x) (hc : shortcutStep^[k] x = x) :
    (k : ℝ) * Real.log 2 -
        (((range k).filter (fun j => (shortcutStep^[j] x) % 2 = 1)).card : ℝ) * Real.log 3 =
      ∑ j ∈ (range k).filter (fun j => (shortcutStep^[j] x) % 2 = 1),
        Real.log (1 + 1 / (3 * ((shortcutStep^[j] x : ℕ) : ℝ))) := by
  set y : ℕ → ℕ := fun j => shortcutStep^[j] x
  set F := (range k).filter (fun j => y j % 2 = 1)
  set G := (range k).filter (fun j => ¬ y j % 2 = 1)
  have htel : ∑ j ∈ range k, (Real.log (y (j + 1) : ℝ) - Real.log (y j : ℝ)) = 0 := by
    rw [Finset.sum_range_sub (fun j => Real.log (y j : ℝ))]
    simp only [y]; rw [hc]; simp
  have hstep : ∀ j, Real.log (y (j + 1) : ℝ) - Real.log (y j : ℝ) =
      (if y j % 2 = 1 then Real.log 3 - Real.log 2 + Real.log (1 + 1 / (3 * (y j : ℝ)))
       else -Real.log 2) := by
    intro j
    have : y (j + 1) = shortcutStep (y j) := Function.iterate_succ_apply' _ _ _
    rw [this, log_step (iter_pos hx j)]; ring
  simp_rw [hstep] at htel
  rw [Finset.sum_ite] at htel
  have hFG : (F.card : ℝ) + G.card = k := by
    have := Finset.card_filter_add_card_filter_not (s := range k) (fun j => y j % 2 = 1)
    rw [card_range] at this; exact_mod_cast this
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const] at htel
  simp only [nsmul_eq_mul] at htel
  have : (k : ℝ) = F.card + G.card := hFG.symm
  rw [this]
  change _ = ∑ j ∈ F, Real.log (1 + 1 / (3 * ((y j : ℕ) : ℝ)))
  linarith

theorem card_oddSet {x k : ℕ} (hinj : Set.InjOn (fun j => shortcutStep^[j] x) (range k)) :
    (oddSet x k).card = ((range k).filter (fun j => (shortcutStep^[j] x) % 2 = 1)).card := by
  unfold oddSet
  apply card_image_of_injOn
  intro a ha b hb hab
  exact hinj (by simp at ha ⊢; exact ha.1) (by simp at hb ⊢; exact hb.1) hab

theorem sum_oddSet {x k : ℕ} (hinj : Set.InjOn (fun j => shortcutStep^[j] x) (range k))
    (f : ℕ → ℝ) :
    ∑ n ∈ oddSet x k, f n =
      ∑ j ∈ (range k).filter (fun j => (shortcutStep^[j] x) % 2 = 1), f (shortcutStep^[j] x) := by
  unfold oddSet
  apply sum_image
  intro a ha b hb hab
  exact hinj (by simp at ha ⊢; exact ha.1) (by simp at hb ⊢; exact hb.1) hab

/-- **Crandall's identity** on the set `O` of odd cycle elements. -/
theorem crandall {x k : ℕ} (hx : 0 < x) (hc : shortcutStep^[k] x = x)
    (hinj : Set.InjOn (fun j => shortcutStep^[j] x) (range k)) :
    (k : ℝ) * Real.log 2 - ((oddSet x k).card : ℝ) * Real.log 3 =
      ∑ n ∈ oddSet x k, Real.log (1 + 1 / (3 * (n : ℝ))) := by
  rw [card_oddSet hinj, sum_oddSet hinj (fun n => Real.log (1 + 1 / (3 * (n : ℝ))))]
  exact crandall_indices hx hc

theorem mem_oddSet_pos {x k n : ℕ} (hx : 0 < x) (hn : n ∈ oddSet x k) : 0 < n := by
  unfold oddSet at hn
  obtain ⟨j, -, rfl⟩ := mem_image.mp hn
  exact iter_pos hx j

/-- `3 Λ ≤ ∑_{n ∈ O} 1/n`. -/
theorem three_lambda_le {x k : ℕ} (hx : 0 < x) (hc : shortcutStep^[k] x = x)
    (hinj : Set.InjOn (fun j => shortcutStep^[j] x) (range k)) :
    3 * ((k : ℝ) * Real.log 2 - ((oddSet x k).card : ℝ) * Real.log 3) ≤
      ∑ n ∈ oddSet x k, (1 / (n : ℝ)) := by
  rw [crandall hx hc hinj, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast mem_oddSet_pos hx hn
  have hpos : (0 : ℝ) < 1 + 1 / (3 * n) := by positivity
  have := Real.log_le_sub_one_of_pos hpos
  have e : 1 + 1 / (3 * (n : ℝ)) - 1 = 1 / (3 * n) := by ring
  rw [e] at this
  have e2 : 3 * (1 / (3 * (n : ℝ))) = 1 / n := by field_simp
  linarith

/-- **Harmonic-mean bound**: `m / ∑_{n ∈ O} 1/n ≤ m / (3Λ)` when `Λ > 0`. -/
theorem harmonic_le {x k : ℕ} (hx : 0 < x) (hc : shortcutStep^[k] x = x)
    (hinj : Set.InjOn (fun j => shortcutStep^[j] x) (range k))
    (hΛ : 0 < (k : ℝ) * Real.log 2 - ((oddSet x k).card : ℝ) * Real.log 3) :
    ((oddSet x k).card : ℝ) / ∑ n ∈ oddSet x k, (1 / (n : ℝ)) ≤
      ((oddSet x k).card : ℝ) /
        (3 * ((k : ℝ) * Real.log 2 - ((oddSet x k).card : ℝ) * Real.log 3)) :=
  div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (three_lambda_le hx hc hinj)

/-- Non-vacuity: the trivial cycle `1 → 2` has `k = 2`, `O = {1}`, and `Λ = log (4/3) > 0`. -/
example : shortcutStep^[2] 1 = 1 ∧ oddSet 1 2 = {1} := by decide

end CollatzConjecture.CrandallHarmonicCycle
