import Mathlib
import Collatz.Community.Ledger.VaryingFloorIteration

/-!
# Harmonic / polynomial / sparse-spike floors

Companion to `VaryingFloorIteration.lean`
(`tendsto_zero_of_sum_tendsto_atTop`: divergent floor-sum kills
alive weight, no uniform floor needed).  This file supplies three
concrete divergent-sum criteria a law-tracking argument might
actually deliver for restart floors `F n` (`F'`/`F4 (m ≤ 6)`),
none of which assumes `inf F > 0`:

(a) harmonic floor `F n ≥ c / (n + 1)`, `c > 0`
    (`tendsto_zero_of_harmonic_floor`), via
    `log (n + 1) ≤ ∑ i < n, 1 / (i + 1)`;
(b) polynomial floor `F n ≥ c / (n + 1) ^ α` for fixed
    `α ∈ [0, 1]` (real power, `tendsto_zero_of_rpow_floor`):
    for base `n + 1 ≥ 1` and `α ≤ 1`,
    `(n + 1) ^ α ≤ n + 1`, so (b) reduces to (a) — no
    `rpow` sum-divergence library result is needed;
(c) sparse-spike floor `F n ≥ 0` and `F (k ^ 2) ≥ c > 0`
    for all `k` (`tendsto_zero_of_spike_floor`), via
    `K * c ≤ ∑ i < K ^ 2, F i` by induction on `K`.

In each case `U n ≥ 0`, `F n ≤ 1` and
`U (n + 1) ≤ (1 - F n) * U n` give `U n → 0`.
Nothing here proves that census restart floors satisfy any of
these lower bounds (that is the law-tracking persistence
problem), nor S cover / StepOnS, pointwise `Q(B)`, callbacks,
or ChartAsk.
-/

namespace CollatzConjecture.HarmonicFloorIteration

open Filter Topology

/-- Harmonic partial sums dominate `log (n + 1)`. -/
theorem log_le_harmonic_sum (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤
      ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by
      push_cast; ring
    rw [hk]
    have hpos1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlog : Real.log ((k : ℝ) + 2) -
        Real.log ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      rw [← Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)]
      calc Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1))
          ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 :=
            Real.log_le_sub_one_of_pos (by positivity)
        _ = 1 / ((k : ℝ) + 1) := by field_simp; ring
    linarith

/-- (a) sum form: a harmonic floor has divergent partial sums. -/
theorem sum_tendsto_atTop_of_harmonic_floor {F : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hF : ∀ n : ℕ, c / ((n : ℝ) + 1) ≤ F n) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, F i)
      atTop atTop := by
  have hlog : Tendsto (fun n : ℕ => c * Real.log ((n : ℝ) + 1))
      atTop atTop := by
    refine Tendsto.const_mul_atTop hc ?_
    refine Real.tendsto_log_atTop.comp ?_
    exact tendsto_atTop_add_const_right atTop 1
      tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono (fun n => ?_) hlog
  calc c * Real.log ((n : ℝ) + 1)
      ≤ c * ∑ i ∈ Finset.range n, 1 / ((i : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (log_le_harmonic_sum n)
          (le_of_lt hc)
    _ = ∑ i ∈ Finset.range n, c / ((i : ℝ) + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ ∑ i ∈ Finset.range n, F i :=
        Finset.sum_le_sum (fun i _ => hF i)

/-- (a) Harmonic floor kills alive weight; no `inf F > 0`. -/
theorem tendsto_zero_of_harmonic_floor {U F : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hFle : ∀ n, F n ≤ 1)
    (hF : ∀ n : ℕ, c / ((n : ℝ) + 1) ≤ F n)
    (hU : ∀ n, 0 ≤ U n)
    (hstep : ∀ n, U (n + 1) ≤ (1 - F n) * U n) :
    Tendsto U atTop (𝓝 0) :=
  CollatzConjecture.VaryingFloorIteration.tendsto_zero_of_sum_tendsto_atTop hFle hU hstep
      (sum_tendsto_atTop_of_harmonic_floor hc hF)

/-- (b) Polynomial floor `c / (n + 1) ^ α`, `α ∈ [0, 1]`,
kills alive weight.  Reduces to (a): for base `≥ 1` and
`α ≤ 1`, `(n + 1) ^ α ≤ n + 1`. -/
theorem tendsto_zero_of_rpow_floor {U F : ℕ → ℝ} {c α : ℝ}
    (hc : 0 < c) (_hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hFle : ∀ n, F n ≤ 1)
    (hF : ∀ n : ℕ, c / (((n : ℝ) + 1) ^ α) ≤ F n)
    (hU : ∀ n, 0 ≤ U n)
    (hstep : ∀ n, U (n + 1) ≤ (1 - F n) * U n) :
    Tendsto U atTop (𝓝 0) := by
  refine tendsto_zero_of_harmonic_floor hc hFle (fun n => ?_)
    hU hstep
  refine le_trans ?_ (hF n)
  have hbase : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hpow : ((n : ℝ) + 1) ^ α ≤ (n : ℝ) + 1 := by
    have h := Real.rpow_le_rpow_of_exponent_le hbase hα1
    rwa [Real.rpow_one] at h
  have hpowpos : (0 : ℝ) < ((n : ℝ) + 1) ^ α :=
    Real.rpow_pos_of_pos (by linarith) α
  calc c / ((n : ℝ) + 1) = c * (1 / ((n : ℝ) + 1)) := by ring
    _ ≤ c * (1 / (((n : ℝ) + 1) ^ α)) :=
        mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le hpowpos hpow) (le_of_lt hc)
    _ = c / (((n : ℝ) + 1) ^ α) := by ring

/-- Spike counting: `K` spikes below `K ^ 2` contribute
at least `K * c` to the partial sum. -/
theorem mul_le_sum_range_sq {F : ℕ → ℝ} {c : ℝ}
    (hF0 : ∀ n, 0 ≤ F n)
    (hspike : ∀ k, c ≤ F (k ^ 2)) (K : ℕ) :
    (K : ℝ) * c ≤ ∑ i ∈ Finset.range (K ^ 2), F i := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hlt : k ^ 2 < (k + 1) ^ 2 :=
      Nat.pow_lt_pow_left (Nat.lt_succ_self k) (by norm_num)
    have hsub : insert (k ^ 2) (Finset.range (k ^ 2)) ⊆
        Finset.range ((k + 1) ^ 2) := by
      intro i hi
      rw [Finset.mem_insert] at hi
      rw [Finset.mem_range]
      rcases hi with rfl | hi
      · exact hlt
      · exact lt_trans (Finset.mem_range.mp hi) hlt
    have hsum : ∑ i ∈ insert (k ^ 2) (Finset.range (k ^ 2)), F i
        ≤ ∑ i ∈ Finset.range ((k + 1) ^ 2), F i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => hF0 i)
    rw [Finset.sum_insert (by simp)] at hsum
    have hk : (((k + 1 : ℕ) : ℝ)) * c = (k : ℝ) * c + c := by
      push_cast; ring
    rw [hk]
    linarith [hspike k]

/-- (c) sum form: a sparse-spike floor has divergent
partial sums. -/
theorem sum_tendsto_atTop_of_spike_floor {F : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hF0 : ∀ n, 0 ≤ F n)
    (hspike : ∀ k, c ≤ F (k ^ 2)) :
    Tendsto (fun n => ∑ i ∈ Finset.range n, F i)
      atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨K, hK⟩ := exists_nat_gt (b / c)
  refine ⟨K ^ 2, fun n hn => ?_⟩
  have hmono : ∑ i ∈ Finset.range (K ^ 2), F i
      ≤ ∑ i ∈ Finset.range n, F i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hn) (fun i _ _ => hF0 i)
  have hKc : b ≤ (K : ℝ) * c := by
    rw [div_lt_iff₀ hc] at hK
    linarith
  exact le_trans hKc
    (le_trans (mul_le_sum_range_sq hF0 hspike K) hmono)

/-- (c) Sparse-spike floor kills alive weight; no
`inf F > 0`, spikes only at squares. -/
theorem tendsto_zero_of_spike_floor {U F : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hFle : ∀ n, F n ≤ 1)
    (hF0 : ∀ n, 0 ≤ F n)
    (hspike : ∀ k, c ≤ F (k ^ 2))
    (hU : ∀ n, 0 ≤ U n)
    (hstep : ∀ n, U (n + 1) ≤ (1 - F n) * U n) :
    Tendsto U atTop (𝓝 0) :=
  CollatzConjecture.VaryingFloorIteration.tendsto_zero_of_sum_tendsto_atTop hFle hU hstep
      (sum_tendsto_atTop_of_spike_floor hc hF0 hspike)

#print axioms log_le_harmonic_sum
#print axioms sum_tendsto_atTop_of_harmonic_floor
#print axioms tendsto_zero_of_harmonic_floor
#print axioms tendsto_zero_of_rpow_floor
#print axioms mul_le_sum_range_sq
#print axioms sum_tendsto_atTop_of_spike_floor
#print axioms tendsto_zero_of_spike_floor

end CollatzConjecture.HarmonicFloorIteration
