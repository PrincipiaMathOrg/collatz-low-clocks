import Collatz.Ledger.SquareTritRow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries

/-! # Domination of all rows by a decreasing total mass -/

namespace CollatzConjecture.SquareTrit

open Filter Function Finset
open scoped Topology

noncomputable def energy (t n : ℕ) : ℝ :=
  (shortcutEndpointScore t n)⁻¹ ^ 2

noncomputable def total (t : ℕ) : ℝ := ∑' n, energy t n

theorem energy_bound (t n : ℕ) : 0 ≤ energy t n ∧ energy t n ≤ 1/(n:ℝ)^2 := by
  constructor
  · exact sq_nonneg _
  by_cases hn : n = 0
  · subst n
    have hz : shortcutStep^[t] 0 = 0 := by
      apply Function.iterate_fixed
      simp [shortcutStep]
    simp [energy,shortcutEndpointScore,hz]
  have hnR : (0:ℝ) < n := by positivity
  have hl : (n:ℝ) ≤ shortcutEndpointScore t n := by
    simpa [shortcutEndpointScore,shortcutOddCount] using
      (shortcutEndpointScore_mono n (Nat.zero_le t))
  rw [energy, inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hnR.le hl _)

theorem sum_energy (t : ℕ) : Summable (energy t) :=
  Summable.of_nonneg_of_le (fun n => (energy_bound t n).1)
    (fun n => (energy_bound t n).2) (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

theorem decreasing : Antitone total := by
  intro u v huv
  apply Summable.tsum_le_tsum _ (sum_energy v) (sum_energy u)
  intro n
  by_cases hn : n = 0
  · exact (energy_bound v n).2.trans (by simp [hn]; exact (energy_bound u 0).1)
  have hl : (n:ℝ) ≤ shortcutEndpointScore u n := by
    simpa [shortcutEndpointScore,shortcutOddCount] using
      shortcutEndpointScore_mono n (Nat.zero_le u)
  have hp : 0 < shortcutEndpointScore u n := lt_of_lt_of_le (by positivity) hl
  unfold energy
  rw [inv_pow, inv_pow, ← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ hp.le (shortcutEndpointScore_mono n huv) _)

theorem tends_zero (h : NoDivergentOrbit) : Tendsto total atTop (𝓝 0) := by
  have ht : Tendsto (fun t => ∑' n, energy t n) atTop (𝓝 (∑' _ : ℕ, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence (Real.summable_one_div_nat_pow.mpr
      (by decide : 1 < 2))
    · intro n
      by_cases hn : n = 0
      · subst n
        have he (t : ℕ) : energy t 0 = 0 := by
          apply le_antisymm _ (energy_bound _ _).1
          simpa using (energy_bound t 0).2
        exact tendsto_const_nhds.congr' (Eventually.of_forall fun t => (he t).symm)
      have ha := tendsto_shortcutEndpointScore_atTop_of_bounded (Nat.pos_of_ne_zero hn)
        (h n (Nat.pos_of_ne_zero hn))
      simpa [energy] using (tendsto_inv_atTop_zero.comp ha).pow 2
    · exact Eventually.of_forall (fun t n => by
        rw [Real.norm_of_nonneg (energy_bound t n).1]
        exact (energy_bound t n).2)
  change Tendsto (fun t => ∑' n, energy t n) atTop (𝓝 0)
  simpa using ht

theorem normalized (t : ℕ) {y : ℕ} (hy : 0 < y) :
    (row t y : ℝ) / (4^t * (y:ℝ)^2) =
      ∑ n ∈ Icc 1 (2^t*y), if shortcutStep^[t] n = y then energy t n else 0 := by
  rw [fibre t hy le_rfl, Nat.cast_sum, Finset.sum_div]
  apply sum_congr rfl
  intro n _
  by_cases hn : shortcutStep^[t] n = y
  · simp only [term, hn, if_true, Nat.cast_pow, Nat.cast_ofNat, energy, shortcutEndpointScore]
    rw [show (9:ℝ) = 3^2 by norm_num, show (4:ℝ) = 2^2 by norm_num,
        pow_right_comm (3:ℝ) 2, pow_right_comm (2:ℝ) 2, inv_div, div_pow, mul_pow]
  · simp [term, hn]

theorem upper (t : ℕ) {y : ℕ} (hy : 0 < y) :
    (row t y : ℝ) / (4^t * (y:ℝ)^2) ≤ total t := by
  rw [normalized t hy]
  refine le_trans ?_ ((sum_energy t).sum_le_tsum (Icc 1 (2^t*y))
    (fun n _ => (energy_bound t n).1))
  apply sum_le_sum
  intro n _
  split
  · exact le_rfl
  · exact (energy_bound t n).1

#print axioms energy_bound
#print axioms sum_energy
#print axioms decreasing
#print axioms tends_zero
#print axioms normalized
#print axioms upper
end CollatzConjecture.SquareTrit
