import Mathlib
import Collatz.Community.Ledger.UniformFloorIteration

/-!
# Varying floors: divergent floor-sum kills alive weight

Companion to `UniformFloorIteration.lean`. The uniform floor
`F n ≥ c > 0` there is sufficient but not necessary for the
coordinator persistence route: restart floors `F n` (the
`F'`/`F4` scalar at restart `n`) may decay, and alive weight
still dies provided the floor-sum diverges.

Model: `U n ≥ 0`, `F n ≤ 1`, and
`U (n+1) ≤ (1 - F n) * U n`. Then

(a) product form `U n ≤ (∏ i < n, (1 - F i)) * U 0`
    (`le_prod_mul_of_step_le`);
(b) exponential form `U n ≤ Real.exp (-∑ i < n, F i) * U 0`
    (`le_exp_neg_sum_mul_of_step_le`), via `1 - x ≤ exp (-x)`;
(c) if the partial floor-sums tend to `atTop`, then
    `U n → 0` (`tendsto_zero_of_sum_tendsto_atTop`) — no
    uniform `c > 0` is needed;
(d) average-floor form: if `∑ i < n, F i ≥ n * c` then
    `U n ≤ Real.exp (-(n * c)) * U 0`
    (`le_exp_neg_nat_mul_of_average_le`), the quantitative
    block estimate the persistence budget evaluates;
(e) threshold form: `Real.exp (-∑ i < n, F i) * U 0 < ε`
    implies `U n < ε` (`lt_of_exp_neg_sum_mul_lt`).

The hypotheses on `F` are explicit: nothing here proves
that census restart floors have divergent sum (that is the
law-tracking persistence problem), nor S cover / StepOnS,
pointwise `Q(B)`, callbacks, or ChartAsk.
-/

namespace CollatzConjecture.VaryingFloorIteration

open Filter Topology

/-- (a) Product form of varying-floor block iteration. -/
theorem le_prod_mul_of_step_le {U F : ℕ → ℝ}
    (hF : ∀ n, F n ≤ 1)
    (hstep : ∀ n, U (n + 1) ≤ (1 - F n) * U n) (n : ℕ) :
    U n ≤ (∏ i ∈ Finset.range n, (1 - F i)) * U 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc U (k + 1) ≤ (1 - F k) * U k := hstep k
      _ ≤ (1 - F k) *
            ((∏ i ∈ Finset.range k, (1 - F i)) * U 0) :=
          mul_le_mul_of_nonneg_left ih (by have := hF k; linarith)
      _ = (∏ i ∈ Finset.range (k + 1), (1 - F i)) * U 0 := by
          rw [Finset.prod_range_succ]; ring

/-- Factorwise product monotonicity (nonnegative factors). -/
theorem prod_le_prod_of_nonneg {s : Finset ℕ} {f g : ℕ → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg (fun i hi =>
        hf i (Finset.mem_insert_of_mem hi)))
      (le_trans (hf a (Finset.mem_insert_self a s))
        (hfg a (Finset.mem_insert_self a s)))

/-- (b) Exponential form: `1 - x ≤ exp (-x)` factorwise. -/
theorem le_exp_neg_sum_mul_of_step_le {U F : ℕ → ℝ}
    (hF : ∀ n, F n ≤ 1)
    (hU0 : 0 ≤ U 0)
    (hstep : ∀ n, U (n + 1) ≤ (1 - F n) * U n) (n : ℕ) :
    U n ≤ Real.exp (-∑ i ∈ Finset.range n, F i) * U 0 := by
  refine le_trans (le_prod_mul_of_step_le hF hstep n) ?_
  refine mul_le_mul_of_nonneg_right ?_ hU0
  have hprod :
      (∏ i ∈ Finset.range n, (1 - F i)) ≤
        ∏ i ∈ Finset.range n, Real.exp (-F i) := by
    refine prod_le_prod_of_nonneg (fun i _ => ?_) (fun i _ => ?_)
    · have := hF i; linarith
    · have h := Real.add_one_le_exp (-F i)
      linarith
  refine le_trans hprod (le_of_eq ?_)
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib]

/-- (c) Divergent floor-sum suffices: `U n → 0` with no
uniform floor. -/
theorem tendsto_zero_of_sum_tendsto_atTop {U F : ℕ → ℝ}
    (hF : ∀ n, F n ≤ 1)
    (hU : ∀ n, 0 ≤ U n)
    (hstep : ∀ n, U (n + 1) ≤ (1 - F n) * U n)
    (hsum : Tendsto (fun n => ∑ i ∈ Finset.range n, F i)
      atTop atTop) :
    Tendsto U atTop (𝓝 0) := by
  have hbound : ∀ n, U n ≤
      Real.exp (-∑ i ∈ Finset.range n, F i) * U 0 :=
    fun n => le_exp_neg_sum_mul_of_step_le hF (hU 0) hstep n
  have hexp : Tendsto
      (fun n => Real.exp (-∑ i ∈ Finset.range n, F i) * U 0)
      atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp hsum
    have := h.mul_const (U 0)
    simpa using this
  exact squeeze_zero hU hbound hexp

/-- (d) Average-floor quantitative form. -/
theorem le_exp_neg_nat_mul_of_average_le {U F : ℕ → ℝ}
    {c : ℝ} {n : ℕ}
    (hF : ∀ k, F k ≤ 1)
    (hU0 : 0 ≤ U 0)
    (hstep : ∀ k, U (k + 1) ≤ (1 - F k) * U k)
    (havg : (n : ℝ) * c ≤ ∑ i ∈ Finset.range n, F i) :
    U n ≤ Real.exp (-((n : ℝ) * c)) * U 0 := by
  refine le_trans
    (le_exp_neg_sum_mul_of_step_le hF hU0 hstep n) ?_
  refine mul_le_mul_of_nonneg_right ?_ hU0
  exact Real.exp_le_exp.mpr (by linarith)

/-- (e) Threshold form for a concrete block count. -/
theorem lt_of_exp_neg_sum_mul_lt {U F : ℕ → ℝ}
    {ε : ℝ} {n : ℕ}
    (hF : ∀ k, F k ≤ 1)
    (hU0 : 0 ≤ U 0)
    (hstep : ∀ k, U (k + 1) ≤ (1 - F k) * U k)
    (hε : Real.exp (-∑ i ∈ Finset.range n, F i) * U 0 < ε) :
    U n < ε :=
  lt_of_le_of_lt
    (le_exp_neg_sum_mul_of_step_le hF hU0 hstep n) hε

#print axioms le_prod_mul_of_step_le
#print axioms le_exp_neg_sum_mul_of_step_le
#print axioms tendsto_zero_of_sum_tendsto_atTop
#print axioms le_exp_neg_nat_mul_of_average_le
#print axioms lt_of_exp_neg_sum_mul_lt

end CollatzConjecture.VaryingFloorIteration
