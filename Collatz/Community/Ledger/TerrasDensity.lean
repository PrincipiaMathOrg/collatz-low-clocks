import Mathlib
import Collatz.Community.Ledger.TerrasStuckCount

/-! # Almost every start descends below itself (Terras 1976, Everett 1977)

`bad_ratio`: for every `δ > 0` some level `k` has `#bad_k / 2^k < δ`, from
`TerrasBadCount.bad_count` (`(#bad_k / 2^k)^8 ≤ (390625/497664)^k`).

`density_zero`: the proportion of `n < N` whose shortcut orbit never falls below `n`
tends to `0`. With `k` as above, `TerrasStuckCount.stuck_count` bounds their number by
`(#bad_k + 1)(N/2^k + 1) + ∑_{r<2^k} T^k r`. -/

namespace CollatzConjecture.TerrasDensity


open CollatzConjecture Finset Filter Topology

theorem bad_ratio {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ((TerrasStuckCount.bad k).card : ℝ) / 2 ^ k < δ := by
  have hρ : Tendsto (fun k : ℕ => ((390625 : ℝ) / 497664) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [hρ.eventually (gt_mem_nhds (show (0 : ℝ) < δ ^ 8 by positivity))] with k hk
  by_contra hge
  push_neg at hge
  have hnat : ((TerrasStuckCount.bad k).card : ℝ) ^ 8 * 1944 ^ k ≤ 390625 ^ k := by
    exact_mod_cast TerrasBadCount.bad_count k
  have h256 : ((2 : ℝ) ^ k) ^ 8 = 256 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hx : (((TerrasStuckCount.bad k).card : ℝ) / 2 ^ k) ^ 8 ≤ ((390625 : ℝ) / 497664) ^ k := by
    rw [div_pow, h256, div_pow, div_le_div_iff₀ (by positivity) (by positivity),
      show (497664 : ℝ) ^ k = 1944 ^ k * 256 ^ k by rw [← mul_pow]; norm_num]
    calc ((TerrasStuckCount.bad k).card : ℝ) ^ 8 * (1944 ^ k * 256 ^ k)
        = (((TerrasStuckCount.bad k).card : ℝ) ^ 8 * 1944 ^ k) * 256 ^ k := by ring
      _ ≤ 390625 ^ k * 256 ^ k := mul_le_mul_of_nonneg_right hnat (by positivity)
  have := pow_le_pow_left₀ hδ.le hge 8
  linarith

open Classical in
/-- **Terras.** The starts `n < N` whose shortcut orbit never drops below `n` have density `0`. -/
theorem density_zero :
    Tendsto (fun N : ℕ => (((range N).filter fun n => ∀ j, n ≤ shortcutStep^[j] n).card : ℝ) / N)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h2 : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k, hk1, hk2⟩ := ((bad_ratio (show (0 : ℝ) < ε / 4 by positivity)).and
    (h2.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)))).exists
  rw [div_pow, one_pow] at hk2
  set b := (TerrasStuckCount.bad k).card
  set C := ∑ r ∈ range (2 ^ k), shortcutStep^[k] r
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * ((b : ℝ) + 1 + C) / ε)
  refine ⟨N₀ + 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hsub : ((range N).filter fun n => ∀ j, n ≤ shortcutStep^[j] n) ⊆
      (range N).filter fun n => n ≤ shortcutStep^[k] n := fun n hn => by
    simp only [mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2 k⟩
  have hst := (card_le_card hsub).trans (TerrasStuckCount.stuck_count k N)
  set c := ((range N).filter fun n => ∀ j, n ≤ shortcutStep^[j] n).card
  have hc : (c : ℝ) ≤ (b + 1) * (((N / 2 ^ k : ℕ) : ℝ) + 1) + C := by exact_mod_cast hst
  have hdiv : ((N / 2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) / 2 ^ k := by
    have := Nat.cast_div_le (α := ℝ) (m := N) (n := 2 ^ k)
    simpa using this
  have hD : 4 * ((b : ℝ) + 1 + C) < ε * N := by
    have h' : 4 * ((b : ℝ) + 1 + C) / ε < N :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast (by omega : N₀ ≤ N))
    rw [div_lt_iff₀ hε] at h'
    linarith
  have hbN : (N : ℝ) * ((b : ℝ) / 2 ^ k + 1 / 2 ^ k) < N * (ε / 2) :=
    mul_lt_mul_of_pos_left (by linarith) hNpos
  have hb0 : (0 : ℝ) ≤ b + 1 := by positivity
  have hc' : (c : ℝ) ≤ N * ((b : ℝ) / 2 ^ k + 1 / 2 ^ k) + ((b : ℝ) + 1 + C) := by
    have := mul_le_mul_of_nonneg_left (add_le_add_right hdiv 1) hb0
    calc (c : ℝ) ≤ (b + 1) * (((N / 2 ^ k : ℕ) : ℝ) + 1) + C := hc
      _ ≤ (b + 1) * ((N : ℝ) / 2 ^ k + 1) + C := by linarith
      _ = N * ((b : ℝ) / 2 ^ k + 1 / 2 ^ k) + ((b : ℝ) + 1 + C) := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hNpos]
  linarith

end CollatzConjecture.TerrasDensity
