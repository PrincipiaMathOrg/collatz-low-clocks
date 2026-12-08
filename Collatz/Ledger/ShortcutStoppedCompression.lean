import Collatz.Ledger.ShortcutCriticalEntry
import Collatz.Ledger.ShortcutForkFirstContact

/-! # First inverse-slope crossing and smaller actual ancestors -/

namespace CollatzConjecture

open Function

/-- The inverse of the homogeneous multiplier on an actual shortcut prefix. -/
noncomputable def shortcutInversePrefixSlope (t n : ℕ) : ℝ :=
  (2 : ℝ) ^ t / (shortcutSlope t n : ℝ)

private theorem shortcutInversePrefixSlope_pos (t n : ℕ) :
    0 < shortcutInversePrefixSlope t n := by
  unfold shortcutInversePrefixSlope
  rw [shortcutSlope_eq_three_pow, Nat.cast_pow, Nat.cast_ofNat]
  positivity

private theorem shortcutInversePrefixSlope_scaled_succ (t n : ℕ) :
    shortcutInversePrefixSlope (t + 1) n * (shortcutStep^[t + 1] n : ℝ) =
      shortcutInversePrefixSlope t n * (shortcutStep^[t] n : ℝ) +
        if Even (shortcutStep^[t] n) then 0 else shortcutInversePrefixSlope t n / 3 := by
  let x := shortcutStep^[t] n
  have hnext : shortcutStep^[t + 1] n = shortcutStep x := by rw [iterate_succ_apply']
  have hs : shortcutSlope (t + 1) n =
      shortcutSlope t n * (if Even x then 1 else 3) := by
    rw [shortcutSlope_add]
    simp [x, shortcutSlope]
  have hp : (shortcutSlope t n : ℝ) ≠ 0 := by
    rw [shortcutSlope_eq_three_pow, Nat.cast_pow, Nat.cast_ofNat]
    positivity
  rw [hnext, shortcutInversePrefixSlope, hs, pow_succ]
  change (2 : ℝ) ^ t * 2 / ((shortcutSlope t n * (if Even x then 1 else 3) : ℕ) : ℝ) *
      (shortcutStep x : ℝ) =
    shortcutInversePrefixSlope t n * (x : ℝ) +
      if Even x then 0 else shortcutInversePrefixSlope t n / 3
  by_cases he : Even x
  · have hn : 2 * shortcutStep x = x := by
      rw [shortcutStep, ite_eq_left he]
      have := Nat.even_iff.mp he
      omega
    have hr : 2 * (shortcutStep x : ℝ) = (x : ℝ) := by exact_mod_cast hn
    simp only [he, ite_true, mul_one, add_zero, shortcutInversePrefixSlope]
    field_simp [hp]
    linear_combination hr
  · have hn : 2 * shortcutStep x = 3 * x + 1 := by
      rw [shortcutStep, ite_eq_right he]
      rw [Nat.even_iff] at he
      omega
    have hr : 2 * (shortcutStep x : ℝ) = 3 * (x : ℝ) + 1 := by exact_mod_cast hn
    simp only [he, ite_false, Nat.cast_mul, Nat.cast_ofNat, shortcutInversePrefixSlope]
    field_simp [hp]
    linear_combination hr

/-- At a first crossing of the inverse-slope threshold, the endpoint is bounded
    by the compressed source and one third of the elapsed shortcut clock. -/
theorem shortcutIterate_le_of_inversePrefixSlope_crossing {n t : ℕ} {L : ℝ}
    (hL : 0 < L) (hstop : L ≤ shortcutInversePrefixSlope t n)
    (hprefix : ∀ s < t, shortcutInversePrefixSlope s n ≤ L) :
    (shortcutStep^[t] n : ℝ) ≤ (n : ℝ) / L + (t : ℝ) / 3 := by
  have hscaled : shortcutInversePrefixSlope t n * (shortcutStep^[t] n : ℝ) ≤
      (n : ℝ) + (t : ℝ) * L / 3 := by
    clear hstop
    induction t with
    | zero => simp [shortcutInversePrefixSlope, shortcutSlope]
    | succ t ih =>
      have hold := ih (fun s hs => hprefix s (by omega))
      have hnow := hprefix t (by omega)
      rw [shortcutInversePrefixSlope_scaled_succ, Nat.cast_succ]
      split_ifs <;> linarith
  have h := (mul_le_mul_of_nonneg_right hstop (Nat.cast_nonneg _)).trans hscaled
  have hdiv : (shortcutStep^[t] n : ℝ) ≤ ((n : ℝ) + (t : ℝ) * L / 3) / L :=
    (le_div_iff₀ hL).2 (by simpa only [mul_comm] using h)
  convert hdiv using 1
  field_simp [hL.ne']

private theorem shortcutStopped_iterate_unit {n : ℕ} (hn : ¬ 3 ∣ n) (t : ℕ) :
    ¬ 3 ∣ shortcutStep^[t] n := by
  induction t with
  | zero => exact hn
  | succ t ih =>
    rw [iterate_succ_apply']
    rw [Nat.dvd_iff_mod_eq_zero] at ih ⊢
    by_cases he : Even (shortcutStep^[t] n)
    · rw [shortcutStep, ite_eq_left he]
      rw [Nat.even_iff] at he
      omega
    · rw [shortcutStep, ite_eq_right he]
      rw [Nat.even_iff] at he
      omega

/-- A crossing before the later visit to an odd target certifies an actual odd
    predecessor below the compressed height bound and prime to three. -/
theorem shortcut_exists_odd_unit_visitor_of_inversePrefixSlope_crossing
    {n q t : ℕ} {L : ℝ} (hn : 0 < n) (hu : ¬ 3 ∣ n) (hq : Odd q)
    (hafter : shortcutReachesTarget q (shortcutStep^[t] n))
    (hL : 0 < L) (hstop : L ≤ shortcutInversePrefixSlope t n)
    (hprefix : ∀ s < t, shortcutInversePrefixSlope s n ≤ L) :
    ∃ m : ℕ, Odd m ∧ ¬ 3 ∣ m ∧ (m : ℝ) ≤ (n : ℝ) / L + (t : ℝ) / 3 ∧
      shortcutReachesTarget q m := by
  let x := shortcutStep^[t] n
  have hx : 0 < x := by
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate t n
    change 0 < shortcutStep^[t] n
    rw [← hi]
    exact iterate_collatzStep_pos hn i
  obtain ⟨d, m, hm, hshape⟩ := Nat.exists_eq_two_pow_mul_odd hx.ne'
  obtain ⟨k, hk⟩ := hafter
  change shortcutStep^[k] x = q at hk
  have hdk : d ≤ k := by
    by_contra! hd
    have hform : x = 2 ^ k * (2 ^ (d - k) * m) := by
      rw [hshape, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hd.le]
    rw [hform, shortcutFork_halvings] at hk
    obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (show d - k ≠ 0 by omega)
    apply Nat.not_even_iff_odd.mpr hq
    rw [← hk, he, pow_succ]
    exact ⟨2 ^ e * m, by ring⟩
  have hhit : shortcutStep^[d] x = m := by rw [hshape, shortcutFork_halvings]
  have hmle : m ≤ x := by
    rw [hshape]
    have hp : 1 ≤ (2 : ℕ) ^ d := show 0 < (2 : ℕ) ^ d by positivity
    simpa only [one_mul] using Nat.mul_le_mul_right m hp
  have hunit : ¬ 3 ∣ x := shortcutStopped_iterate_unit hu t
  have hmunit : ¬ 3 ∣ m := by
    intro hdvd
    apply hunit
    rw [hshape]
    exact dvd_mul_of_dvd_right hdvd (2 ^ d)
  refine ⟨m, hm, hmunit,
    (show (m : ℝ) ≤ (x : ℝ) by exact_mod_cast hmle).trans
      (shortcutIterate_le_of_inversePrefixSlope_crossing hL hstop hprefix), k - d, ?_⟩
  rwa [← hhit, ← iterate_add_apply, Nat.sub_add_cancel hdk]

#print axioms shortcutIterate_le_of_inversePrefixSlope_crossing
#print axioms shortcut_exists_odd_unit_visitor_of_inversePrefixSlope_crossing

end CollatzConjecture
