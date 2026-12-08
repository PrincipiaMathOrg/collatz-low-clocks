import Collatz.Ledger.ShortcutDrift
import Collatz.Ledger.OddMergerObstruction

/-! # Exact gain at a fixed shortcut clock on a short height interval -/

namespace CollatzConjecture

open Finset

/-- The total log correction on the first `h` shortcut steps. -/
noncomputable def matchedClockCorrection (h n : ℕ) : ℝ :=
  ∑ i ∈ range h, shortcutLogCorrection (shortcutStep^[i] n)

private theorem matchedClockCorrection_nonneg (h n : ℕ) :
    0 ≤ matchedClockCorrection h n := by
  exact sum_nonneg (fun _ _ => shortcutLogCorrection_nonneg _)

private theorem matchedClock_log_identity {n : ℕ} (hn : 0 < n) (h : ℕ) :
    Real.log (shortcutStep^[h] n : ℝ) =
      Real.log (n : ℝ) + (shortcutOddCount h n : ℝ) * Real.log 3 -
        (h : ℝ) * Real.log 2 + matchedClockCorrection h n := by
  rw [log_shortcutIterate_eq_parityDrift_add_correction hn h]
  simp [shortcutParityDrift, shortcutSlope_eq_three_pow, Nat.cast_pow, Real.log_pow,
    matchedClockCorrection, add_sub_assoc]

/-- Two positive sources an integral factor of at most two apart reaching the
same target at the same shortcut clock have the same odd count, provided both
log corrections lie under the given cap. -/
theorem shortcutOddCount_eq_of_common_clock_of_factor_two
    {h n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hnm : n ≤ 2 * m) (hmn : m ≤ 2 * n)
    (hit : shortcutStep^[h] n = shortcutStep^[h] m)
    (cn : matchedClockCorrection h n ≤ Real.log (4 / 3 : ℝ))
    (cm : matchedClockCorrection h m ≤ Real.log (4 / 3 : ℝ)) :
    shortcutOddCount h n = shortcutOddCount h m := by
  have log_le (u v : ℕ) (hu : 0 < u) (hv : 0 < v) (huv : u ≤ 2 * v) :
      Real.log (u : ℝ) ≤ Real.log 2 + Real.log (v : ℝ) := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (v : ℝ) ≠ 0)]
    apply Real.log_le_log (by positivity)
    exact_mod_cast huv
  have cap : Real.log 2 + Real.log (4 / 3 : ℝ) < Real.log 3 := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (4 / 3 : ℝ) ≠ 0)]
    apply Real.log_lt_log <;> norm_num
  have hp : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hnLog := matchedClock_log_identity hn h
  have hmLog := matchedClock_log_identity hm h
  have endpoint := congrArg (fun j : ℕ => Real.log (j : ℝ)) hit
  rcases lt_trichotomy (shortcutOddCount h n) (shortcutOddCount h m) with hlt | heq | hlt
  · have hc : (shortcutOddCount h n : ℝ) + 1 ≤ (shortcutOddCount h m : ℝ) := by
      exact_mod_cast (show shortcutOddCount h n + 1 ≤ shortcutOddCount h m by omega)
    have hmul := mul_le_mul_of_nonneg_right hc hp
    have hsrc := log_le n m hn hm hnm
    have hcorr := matchedClockCorrection_nonneg h m
    linarith
  · exact heq
  · have hc : (shortcutOddCount h m : ℝ) + 1 ≤ (shortcutOddCount h n : ℝ) := by
      exact_mod_cast (show shortcutOddCount h m + 1 ≤ shortcutOddCount h n by omega)
    have hmul := mul_le_mul_of_nonneg_right hc hp
    have hsrc := log_le m n hm hn hmn
    have hcorr := matchedClockCorrection_nonneg h n
    linarith

/-- On the shell `(X/2,X]` a fixed shortcut clock and endpoint give at most
one odd count under the cap. The correction bounds are explicit hypotheses. -/
theorem shortcutOddCount_eq_of_common_clock_in_dyadic_shell
    {X h n m : ℕ} (hn : X < 2 * n) (hnX : n ≤ X) (hm : X < 2 * m) (hmX : m ≤ X)
    (hit : shortcutStep^[h] n = shortcutStep^[h] m)
    (cn : matchedClockCorrection h n ≤ Real.log (4 / 3 : ℝ))
    (cm : matchedClockCorrection h m ≤ Real.log (4 / 3 : ℝ)) :
    shortcutOddCount h n = shortcutOddCount h m :=
  shortcutOddCount_eq_of_common_clock_of_factor_two
    (by omega) (by omega) (by omega) (by omega) hit cn cm

/-- A finite set of clock cells carrying mass at least `B` has squared
cell energy at least `B²` divided by their number. -/
theorem matchedClock_energy_lower {ι : Type*} (s : Finset ι) (w : ι → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hmass : B ≤ ∑ i ∈ s, w i) :
    B ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, w i ^ 2 := by
  have hc := sum_mul_sq_le_sq_mul_sq s w (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, nsmul_eq_mul] at hc
  have hsq := (sq_le_sq₀ hB (hB.trans hmass)).2 hmass
  simpa only [mul_comm] using hsq.trans hc

/-- A set of timed sources contributes a finite marked-energy lower bound
when all its marks are at least one half. -/
theorem matchedClock_energy_lower_of_timed_sources
    (sources clocks : Finset ℕ) (clock : ℕ → ℕ) (mark : ℕ → ℝ)
    (hclock : ∀ n ∈ sources, clock n ∈ clocks)
    (hmark : ∀ n ∈ sources, 1 / 2 ≤ mark n) :
    ((sources.card : ℝ) / 2) ^ 2 ≤ (clocks.card : ℝ) *
      ∑ h ∈ clocks, (∑ n ∈ sources.filter (fun n => clock n = h), mark n) ^ 2 := by
  apply matchedClock_energy_lower clocks _ (by positivity)
  rw [sum_fiberwise_of_maps_to hclock]
  calc
    (sources.card : ℝ) / 2 = ∑ _n ∈ sources, (1 / 2 : ℝ) := by
      simp [div_eq_mul_inv, nsmul_eq_mul]
    _ ≤ ∑ n ∈ sources, mark n := sum_le_sum hmark

#print axioms shortcutOddCount_eq_of_common_clock_of_factor_two
#print axioms shortcutOddCount_eq_of_common_clock_in_dyadic_shell
#print axioms matchedClock_energy_lower
#print axioms matchedClock_energy_lower_of_timed_sources

end CollatzConjecture
