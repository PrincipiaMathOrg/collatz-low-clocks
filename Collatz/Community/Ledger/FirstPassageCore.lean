import Mathlib

/-!
# Postrelease forward first-passage limit: abstract core

Part `lean-1e9eff00ea6e`.  Abstract drawdown/CLT-scaling core:
a uniform exponential drawdown bound `exp(-c * x)` with `c > 0`
is at most `1`, decreasing in `x`, and summable over integer
depths; the full Paid minimum is at most the primitive direct-hit
clock, with equality exactly when the direct hit is no later than
every alternative; fair Bernoulli variance `n / 4` scales to
`1 / 4` under `sqrt n` normalization; signed shell transfer
preserves two-sided density bounds up to the transfer factor.

Explicit remaining, not proved here: exact physical parity
counts, boundary/count proofs for the two relative densities,
signed shell transfer instantiation, and the fair Bernoulli CLT
identifying the Gaussian limits, toward `noDivergentOrbit` /
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace FirstPassageCore

open scoped BigOperators

/-- Exponential drawdown bound is at most one. -/
theorem exp_drawdown_le_one {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) :
    Real.exp (-c * x) ≤ 1 := by
  rw [Real.exp_le_one_iff]
  nlinarith

/-- Exponential drawdown bound decreases with depth. -/
theorem exp_drawdown_mono {c x y : ℝ} (hc : 0 < c) (h : x ≤ y) :
    Real.exp (-c * y) ≤ Real.exp (-c * x) := by
  apply Real.exp_le_exp.mpr
  nlinarith

/-- Summability of the exponential drawdown bound over integer
depths: geometric with ratio `exp (-c) < 1`. -/
theorem summable_exp_drawdown {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-c * n)) := by
  have hratio : Real.exp (-c) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have h : Summable (fun n : ℕ => Real.exp (-c) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hratio
  apply h.congr
  intro n
  rw [← Real.exp_nat_mul]
  ring_nf

/-- Finite drawdown tail: shifted geometric sum bound. -/
theorem exp_drawdown_tail_le {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x)
    (n : ℕ) :
    ∑ i ∈ Finset.range n, Real.exp (-c * (x + i))
      ≤ Real.exp (-c * x) / (1 - Real.exp (-c)) := by
  have hratio : Real.exp (-c) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hfact : ∑ i ∈ Finset.range n, Real.exp (-c * (x + i))
      = Real.exp (-c * x) *
          ∑ i ∈ Finset.range n, Real.exp (-c) ^ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    ring_nf
  rw [hfact]
  have hgeom : ∑ i ∈ Finset.range n, Real.exp (-c) ^ i
      ≤ 1 / (1 - Real.exp (-c)) := by
    rw [geom_sum_eq (ne_of_lt hratio)]
    have hpos : (0 : ℝ) ≤ Real.exp (-c) ^ n := by positivity
    have hden : (0 : ℝ) < 1 - Real.exp (-c) := by linarith
    have heq : (Real.exp (-c) ^ n - 1) / (Real.exp (-c) - 1)
        = (1 - Real.exp (-c) ^ n) / (1 - Real.exp (-c)) := by
      have hne1 : Real.exp (-c) - 1 ≠ 0 := by linarith
      have hne2 : (1 : ℝ) - Real.exp (-c) ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    rw [heq, div_le_div_iff_of_pos_right hden]
    linarith
  calc Real.exp (-c * x) * ∑ i ∈ Finset.range n, Real.exp (-c) ^ i
      ≤ Real.exp (-c * x) * (1 / (1 - Real.exp (-c))) :=
        mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
    _ = Real.exp (-c * x) / (1 - Real.exp (-c)) := by ring

/-- Full Paid minimum versus primitive direct-hit clock. -/
theorem paid_min_le_direct {direct alt : ℕ} :
    min direct alt ≤ direct := min_le_left _ _

/-- Equality case: the minimum is the direct hit exactly when the
direct hit is no later than the alternative. -/
theorem paid_min_eq_direct {direct alt : ℕ} :
    min direct alt = direct ↔ direct ≤ alt := by
  constructor
  · intro h
    rw [← h]
    exact min_le_right _ _
  · intro h
    exact min_eq_left h

/-- Fair Bernoulli CLT scaling: variance `n / 4` normalized by
`sqrt n` gives limiting variance `1 / 4`. -/
theorem clt_variance_scale {n : ℝ} (hn : 0 < n) :
    (n / 4) / (Real.sqrt n) ^ 2 = 1 / 4 := by
  rw [Real.sq_sqrt hn.le]
  field_simp

/-- Signed shell transfer of two-sided density bounds. -/
theorem shell_transfer_bounds {d lo hi t : ℝ}
    (ht : 0 ≤ t) (hlo : lo ≤ d) (hhi : d ≤ hi) :
    t * lo ≤ t * d ∧ t * d ≤ t * hi :=
  ⟨mul_le_mul_of_nonneg_left hlo ht,
   mul_le_mul_of_nonneg_left hhi ht⟩

end FirstPassageCore
