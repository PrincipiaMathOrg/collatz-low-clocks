import Collatz.Ledger.OddMergerObstruction
import Collatz.Reduction

/-!
# Inverse replay at a congruent smaller terminal state

Subtracting a multiple of the odd-step slope at the terminal state subtracts
the corresponding multiple of the dyadic clock at the initial state. The
replayed path has the same odd count. Replaying a positive path at `1` then
precludes any increase between its original endpoints.
-/

namespace CollatzConjecture

open Function

/-- Replaying a finite shortcut path at a positive lower terminal state
preserves the odd count and transports a change of `3^k * q` at the endpoint
to an exact change of `2^h * q` at the beginning. -/
theorem shortcut_inverse_replay (h x z q : ℕ) (hz : 0 < z)
    (hterminal : shortcutStep^[h] x = z + 3 ^ shortcutOddCount h x * q) :
    ∃ u : ℕ, 0 < u ∧ shortcutStep^[h] u = z ∧
      shortcutOddCount h u = shortcutOddCount h x ∧ x = u + 2 ^ h * q := by
  have hterm : shortcutStep^[h] x = z + shortcutSlope h x * q := by
    simpa only [shortcutSlope_eq_three_pow] using hterminal
  have hscaled : shortcutSlope h x * q ≤ shortcutStep^[h] x := by omega
  have hstart : 2 ^ h * q ≤ x := by
    exact Nat.le_of_not_gt fun hlt => (Nat.not_lt_of_ge hscaled)
      ((shortcutIterate_lt_slope_mul_iff h x q).mpr hlt)
  obtain ⟨hslope, hfinish⟩ := shortcutIterate_sub_pow_block h x q hscaled
  let u := x - 2 ^ h * q
  have hfinish' : shortcutStep^[h] u = z := by
    change shortcutStep^[h] u = shortcutStep^[h] x - shortcutSlope h x * q at hfinish
    omega
  have hzero : ∀ j : ℕ, shortcutStep^[j] 0 = 0 := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      simpa only [iterate_succ_apply', ih] using (show shortcutStep 0 = 0 by decide)
  have hu : 0 < u := by
    by_contra! hnot
    have hu0 : u = 0 := by omega
    rw [hu0, hzero] at hfinish'
    omega
  refine ⟨u, hu, hfinish', ?_, (Nat.sub_add_cancel hstart).symm⟩
  apply Nat.pow_right_injective (by decide : 2 ≤ (3 : ℕ))
  simpa only [shortcutSlope_eq_three_pow] using hslope

/-- A shortcut path whose positive terminal state is congruent to `1` modulo
its full odd-step slope cannot end above its start. Its slope is at most its
dyadic clock. -/
theorem shortcut_terminal_modEq_one_bounds (h x : ℕ)
    (hx : 0 < x)
    (hmod : shortcutStep^[h] x ≡ 1 [MOD 3 ^ shortcutOddCount h x]) :
    3 ^ shortcutOddCount h x ≤ 2 ^ h ∧ shortcutStep^[h] x ≤ x := by
  let y := shortcutStep^[h] x
  have hy : 0 < y := by
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate h x
    change 0 < shortcutStep^[h] x
    rw [← hi]
    exact iterate_collatzStep_pos hx i
  have hdiv : 3 ^ shortcutOddCount h x ∣ y - 1 :=
    (Nat.modEq_iff_dvd' hy).mp hmod.symm
  obtain ⟨q, hq⟩ := hdiv
  have hterminal : y = 1 + 3 ^ shortcutOddCount h x * q := by omega
  obtain ⟨u, hu, hu_end, hu_count, hu_start⟩ := shortcut_inverse_replay h x 1 q (by decide) hterminal
  have hslope := shortcutSlope_mul_le_shortcutIterate h u
  rw [shortcutSlope_eq_three_pow, hu_count, hu_end, mul_one] at hslope
  have hclock : 3 ^ shortcutOddCount h x ≤ 2 ^ h := by
    calc
      3 ^ shortcutOddCount h x = 3 ^ shortcutOddCount h x * 1 := (Nat.mul_one _).symm
      _ ≤ 3 ^ shortcutOddCount h x * u := Nat.mul_le_mul_left _ hu
      _ ≤ 2 ^ h := hslope
  refine ⟨hclock, ?_⟩
  calc
    y = 1 + 3 ^ shortcutOddCount h x * q := hterminal
    _ ≤ u + 2 ^ h * q := Nat.add_le_add hu (Nat.mul_le_mul_right q hclock)
    _ = x := hu_start.symm

/-- A path from a smaller positive ancestor to `1` modulo `3^L` must use
strictly more than `L` odd inputs. -/
theorem shortcut_oddCount_gt_of_terminal_modEq_one {h x L : ℕ} (hx : 0 < x)
    (hinc : x < shortcutStep^[h] x) (hmod : shortcutStep^[h] x ≡ 1 [MOD 3 ^ L]) :
    L < shortcutOddCount h x := by
  by_contra! hcount
  have hy : 1 ≤ shortcutStep^[h] x := by omega
  have hdiv := (Nat.modEq_iff_dvd' hy).mp hmod.symm
  have hmod' : shortcutStep^[h] x ≡ 1 [MOD 3 ^ shortcutOddCount h x] := by
    exact ((Nat.modEq_iff_dvd' hy).mpr ((pow_dvd_pow (3 : ℕ) hcount).trans hdiv)).symm
  exact (Nat.not_lt_of_ge (shortcut_terminal_modEq_one_bounds h x hx hmod').2) hinc

end CollatzConjecture
