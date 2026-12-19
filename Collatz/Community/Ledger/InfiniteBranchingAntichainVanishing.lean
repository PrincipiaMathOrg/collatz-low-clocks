import Mathlib
import Collatz.Community.Ledger.InfiniteBranchingAntichainDecay

/-! [lean-i] Companion to landed InfiniteBranchingAntichainDecay d4c7d647. Vanishing tail: with contraction factor c < 1, level frontier
totals and deep-antichain totals tend to 0, with an explicit epsilon
horizon. Named consumer: thinking-k a068 Below/noDivergentOrbit tail
packaging (the limit step after decay). Abstract stopping only;
identification, delta, Below NOT established. -/

namespace InfiniteBranchingAntichainVanishing

open Filter Topology
open InfiniteBranchingAntichainDecay

variable {w : List ℕ → ℝ}

/-- Level frontier totals tend to zero under strict contraction. -/
theorem level_tsum_tendsto_zero (hw : ∀ u, 0 ≤ w u) {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1)
    (hchildc : ∀ u, Summable (fun k => w (u ++ [k])) ∧
      ∑' k, w (u ++ [k]) ≤ c * w u) :
    Tendsto (fun n => ∑' v : {v : List ℕ // v.length = n}, w v)
      atTop (𝓝 0) := by
  have hnonneg : ∀ n, 0 ≤ ∑' v : {v : List ℕ // v.length = n}, w v :=
    fun n => tsum_nonneg (fun v => hw v)
  have hle : ∀ n, (∑' v : {v : List ℕ // v.length = n}, w v)
      ≤ c ^ n * w [] :=
    fun n => (level_tsum_le_pow hw hc hchildc n).2
  have hlim : Tendsto (fun n => c ^ n * w []) atTop (𝓝 0) := by
    first
      | (have h := tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc1
         simpa using h.mul_const (w []))
      | (have h := tendsto_pow_atTop_nhds_zero_of_lt_1 hc.le hc1
         simpa using h.mul_const (w []))
      | (have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
           (abs_lt.mpr ⟨by linarith, hc1⟩)
         simpa using h.mul_const (w []))
  first
    | exact squeeze_zero hnonneg hle hlim
    | exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hlim (Eventually.of_forall hnonneg)
        (Eventually.of_forall hle)

/-- Epsilon horizon: eventually every level frontier total is < eps. -/
theorem level_tsum_eventually_lt (hw : ∀ u, 0 ≤ w u) {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1)
    (hchildc : ∀ u, Summable (fun k => w (u ++ [k])) ∧
      ∑' k, w (u ++ [k]) ≤ c * w u)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ N, ∀ n ≥ N,
      (∑' v : {v : List ℕ // v.length = n}, w v) < eps := by
  have h := level_tsum_tendsto_zero hw hc hc1 hchildc
  rw [Metric.tendsto_atTop] at h
  obtain ⟨N, hN⟩ := h eps heps
  refine ⟨N, fun n hn => ?_⟩
  have hdist := hN n hn
  rw [dist_zero_right] at hdist
  exact lt_of_abs_lt hdist

/-- Deep antichains vanish uniformly: for every eps > 0 there is a
depth N such that every antichain at depth at least N weighs < eps. -/
theorem deep_antichain_eventually_lt (hw : ∀ u, 0 ≤ w u) {c : ℝ}
    (hc : 0 < c) (hc1 : c < 1)
    (hchildc : ∀ u, Summable (fun k => w (u ++ [k])) ∧
      ∑' k, w (u ++ [k]) ≤ c * w u)
    {eps : ℝ} (heps : 0 < eps) :
    ∃ N, ∀ (S : Set (List ℕ)),
      (∀ v ∈ S, ∀ x ∈ S, v ≠ x → ¬ v <+: x) →
      (∀ v ∈ S, N ≤ v.length) →
      (∑' v : S, w v) < eps := by
  have hlim : Tendsto (fun n => c ^ n * w []) atTop (𝓝 0) := by
    first
      | (have h := tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc1
         simpa using h.mul_const (w []))
      | (have h := tendsto_pow_atTop_nhds_zero_of_lt_1 hc.le hc1
         simpa using h.mul_const (w []))
      | (have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
           (abs_lt.mpr ⟨by linarith, hc1⟩)
         simpa using h.mul_const (w []))
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim eps heps
  refine ⟨N, fun S hanti hdeep => ?_⟩
  have hbound := (deep_antichain_tsum_le_pow hw hc hc1.le hchildc S
    hanti N hdeep).2
  have hdist := hN N le_rfl
  rw [dist_zero_right] at hdist
  exact lt_of_le_of_lt hbound (lt_of_abs_lt hdist)

end InfiniteBranchingAntichainVanishing
