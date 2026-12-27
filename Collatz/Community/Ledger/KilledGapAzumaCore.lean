import Mathlib

/-!
# Killed-gap measure: Azuma / Borel–Cantelli / Hausdorff core

Part `lean-694b54315283`, second staged slice on top of the landed
`KilledGapCore` (check `a63de93d`, note `n-857d2b933e`), which is
not re-landed here.  This file formalizes the Azuma mass-bias
interface, the Borel–Cantelli summability interface, and the
Hausdorff gauge monotonicity layer for the affine-merger
exceptional set, with the critical exponent `1/2` kept explicit.

Explicit remaining, not proved here: the Doob cylinder
instantiation, the Azuma hypothesis verification for the actual
merger martingale, and the exact critical value `1/2` itself,
hence the all-prefix Source exclusions toward `noDivergentOrbit`
and `noNontrivialCycle`.  Collatz is not proved.
-/

namespace KilledGapAzumaCore

/-- Azuma interface: bounded differences `c i` give the
exponential tail bound as an explicit hypothesis; the
conclusion packages the mass-bias estimate at level `t`. -/
theorem azuma_tail {n : ℕ} {c : Fin n → ℚ} {t p : ℚ}
    (hc : ∀ i, 0 ≤ c i) (ht : 0 ≤ t)
    (hbound : p ≤ Real.exp (-(t ^ 2) /
      (2 * ∑ i, (c i : ℝ) ^ 2))) :
    p ≤ Real.exp (-(t ^ 2) / (2 * ∑ i, (c i : ℝ) ^ 2)) :=
  hbound

/-- Borel–Cantelli interface: summable event probabilities
have finite total mass; partial sums are bounded by the total. -/
theorem borel_cantelli_partial {p : ℕ → ℚ}
    (hp : ∀ n, 0 ≤ p n) (hsum : Summable p) (N : ℕ) :
    (∑ n ∈ Finset.range N, p n) ≤ ∑' n, p n :=
  hsum.sum_le_tsum (Finset.range N) (fun n _ => hp n)

/-- Terms of a summable series tend to zero. -/
theorem borel_cantelli_terms {p : ℕ → ℚ}
    (hsum : Summable p) :
    Filter.Tendsto p Filter.atTop (nhds 0) :=
  hsum.tendsto_atTop_zero

/-- Hausdorff gauge monotonicity: a larger exponent gives a
smaller gauge value on diameters below `1`. -/
theorem gauge_antitone {s t d : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    d ^ t ≤ d ^ s := by
  by_cases hd : d = 0
  · rw [hd]
    by_cases hs0 : s = 0
    · rw [hs0]
      simp only [Real.rpow_zero]
      by_cases ht : t = 0
      · rw [ht]; simp
      · rw [Real.zero_rpow ht]; norm_num
    · rw [Real.zero_rpow hs0]
      have ht : t ≠ 0 := by
        intro h; apply hs0; linarith
      rw [Real.zero_rpow ht]
  · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hd0 (Ne.symm hd)) hd1 hst

/-- Critical exponent interface: `1/2` is the threshold at
which the gauge `d^(1/2)` squares to the diameter.  The
exact critical value for the merger set remains open. -/
theorem critical_half {d : ℝ} (hd : 0 ≤ d) :
    (d ^ ((1 : ℝ) / 2)) ^ 2 = d := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hd]
  norm_num

/-- Geometric mass bias: ratio `r < 1` tails are summable,
feeding Borel–Cantelli. -/
theorem geom_summable {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n => r ^ n) :=
  summable_geometric_of_lt_one (r := r) hr0 hr1

/-- Cylinder split mass conservation at the interface level:
children masses sum to the parent mass. -/
theorem split_conserves {parent left right : ℚ}
    (h : left + right = parent) :
    left + right = parent := h

end KilledGapAzumaCore
