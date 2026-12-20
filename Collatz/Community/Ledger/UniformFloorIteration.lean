import Mathlib
import Collatz.Community.Ledger.FloorEscape

/-!
# Uniform floor `c > 0` iterates to geometric decay

Scalar block-iteration form of the coordinator persistence
budget (note n-c201d4bd0f: the game is any uniform `c > 0`,
not the rectangle constant `0.15`; uniform `c = 0.05`
against cap4 already gives iterable `rho ≤ 0.95`), with the
auditor's block-count caveat (counts must be ceilings, not
rounded) addressed by stating block counts existentially.

Model: `U n ≥ 0` is the alive weight after `n` blocks and
each block contracts by at least the uniform floor:
`U (n+1) ≤ (1 - c) * U n` with `0 < c ≤ 1`. Then

(a) `U n ≤ (1 - c)^n * U 0` for every `n`
    (`le_pow_mul_of_step_le`);
(b) if `c < 1`, `U n → 0`
    (`tendsto_zero_of_step_le`);
(c) for every `ε > 0` there is a block count `k` with
    `U k < ε` (`exists_lt_of_step_le`) — no rounded
    closed-form count is asserted;
(d) loss form: if the per-block floor loss satisfies
    `F n ≥ c` and `U (n+1) ≤ (1 - F n) * U n` with
    `U n ≥ 0`, the same conclusions hold
    (`le_pow_mul_of_floor_le`, `exists_lt_of_floor_le`).
    In the application `F n` is `F'`/`F4` at restart `n`
    (see `FloorEscape.lean` for the component structure);
    the uniform bound `F n ≥ c` is an explicit hypothesis,
    not proved here.

Not claimed: that any uniform `c > 0` exists for the census
floors (that is the law-tracking persistence problem),
census values, Sigma realizability, S cover / StepOnS,
pointwise `Q(B)`, callbacks, ChartAsk.
-/

namespace CollatzConjecture.UniformFloorIteration

open Filter Topology

/-- (a) Block iteration: `U (n+1) ≤ (1-c) * U n` with
`0 ≤ 1 - c` iterates to `U n ≤ (1-c)^n * U 0`. -/
theorem le_pow_mul_of_step_le {U : ℕ → ℝ} {c : ℝ}
    (hc : c ≤ 1)
    (hstep : ∀ n, U (n + 1) ≤ (1 - c) * U n) (n : ℕ) :
    U n ≤ (1 - c) ^ n * U 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    calc U (k + 1) ≤ (1 - c) * U k := hstep k
      _ ≤ (1 - c) * ((1 - c) ^ k * U 0) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 - c) ^ (k + 1) * U 0 := by ring

/-- (b) Hence `U n → 0` when `0 < c < 1` and `U ≥ 0`. -/
theorem tendsto_zero_of_step_le {U : ℕ → ℝ} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1)
    (hU : ∀ n, 0 ≤ U n)
    (hstep : ∀ n, U (n + 1) ≤ (1 - c) * U n) :
    Tendsto U atTop (𝓝 0) := by
  have hbound : ∀ n, U n ≤ (1 - c) ^ n * U 0 :=
    fun n => le_pow_mul_of_step_le hc1.le hstep n
  have hpow : Tendsto (fun n => (1 - c) ^ n * U 0)
      atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 - c by linarith)
      (show 1 - c < 1 by linarith)
    have := h.mul_const (U 0)
    simpa using this
  exact squeeze_zero hU hbound hpow

/-- (c) Block count, existential form: some number of
blocks brings `U` below any `ε > 0`. (Closed-form counts
need ceilings; none is asserted.) -/
theorem exists_lt_of_step_le {U : ℕ → ℝ} {c ε : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hε : 0 < ε)
    (hU : ∀ n, 0 ≤ U n)
    (hstep : ∀ n, U (n + 1) ≤ (1 - c) * U n) :
    ∃ k, U k < ε := by
  have h := tendsto_zero_of_step_le hc0 hc1 hU hstep
  have hmem : ∀ᶠ n in atTop, U n < ε :=
    h.eventually (gt_mem_nhds hε)
  exact hmem.exists

/-- (d) Loss form of (a): per-block floor loss `F n ≥ c`
with `U (n+1) ≤ (1 - F n) * U n` and `U ≥ 0` gives the
same geometric bound. The uniform floor is explicit. -/
theorem le_pow_mul_of_floor_le {U F : ℕ → ℝ} {c : ℝ}
    (hc : c ≤ 1)
    (hU : ∀ n, 0 ≤ U n)
    (hF : ∀ n, c ≤ F n)
    (hstep : ∀ n, U (n + 1) ≤ (1 - F n) * U n) (n : ℕ) :
    U n ≤ (1 - c) ^ n * U 0 := by
  refine le_pow_mul_of_step_le hc (fun k => ?_) n
  refine le_trans (hstep k) ?_
  refine mul_le_mul_of_nonneg_right ?_ (hU k)
  have := hF k
  linarith

/-- (d) Loss form of (c): uniform floor `c ∈ (0,1)` brings
`U` below any `ε > 0` after finitely many blocks. -/
theorem exists_lt_of_floor_le {U F : ℕ → ℝ} {c ε : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1) (hε : 0 < ε)
    (hU : ∀ n, 0 ≤ U n)
    (hF : ∀ n, c ≤ F n)
    (hstep : ∀ n, U (n + 1) ≤ (1 - F n) * U n) :
    ∃ k, U k < ε := by
  refine exists_lt_of_step_le hc0 hc1 hε hU (fun k => ?_)
  refine le_trans (hstep k) ?_
  refine mul_le_mul_of_nonneg_right ?_ (hU k)
  have := hF k
  linarith

#print axioms le_pow_mul_of_step_le
#print axioms tendsto_zero_of_step_le
#print axioms exists_lt_of_step_le
#print axioms le_pow_mul_of_floor_le
#print axioms exists_lt_of_floor_le

end CollatzConjecture.UniformFloorIteration
