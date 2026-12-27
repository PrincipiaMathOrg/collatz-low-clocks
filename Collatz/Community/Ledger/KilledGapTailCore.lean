import Mathlib

/-!
# Killed-gap exceptional set: tail-vanishing interface, slice 3

Part `lean-694b54315283`, staged remainder after
`KilledGapCore` and `KilledGapAzumaCore` landed
(note `n-6f295bd590`).

Interface step from a geometric tail bound to vanishing
exceptional mass: if a nonnegative mass `x` is bounded by
every tail `C * r^n` with `0 ≤ r < 1`, then `x = 0`; the
bound is eventually below any positive threshold; and a
summable majorant forces the limsup mass bound to vanish.
This is the abstract Borel-Cantelli conclusion shape.

Explicit remaining, not proved here: the Doob cylinder
instantiation, Azuma verification for the physical process,
and the exact critical logarithmic exponent `1/2`, toward
all-prefix Source exclusions and hence `noDivergentOrbit` /
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace KilledGapTailCore

/-- Geometric tails tend to zero. -/
theorem geom_tail_tendsto {C r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Filter.Tendsto (fun n : ℕ => C * r ^ n) Filter.atTop (nhds 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  simpa using h.const_mul C

/-- Mass bounded by every geometric tail vanishes. -/
theorem mass_eq_zero_of_geom_tail {x C r : ℝ}
    (hx : 0 ≤ x) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbound : ∀ n : ℕ, x ≤ C * r ^ n) : x = 0 := by
  by_contra hne
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
  have hlim := geom_tail_tendsto (C := C) hr0 hr1
  have hev := hlim.eventually (gt_mem_nhds hxpos)
  obtain ⟨n, hn⟩ := Filter.Eventually.exists hev
  exact absurd (hbound n) (not_le.mpr hn)

/-- Geometric tail is eventually below any positive threshold. -/
theorem geom_tail_eventually_lt {C r ε : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ n : ℕ, C * r ^ n < ε := by
  have hlim := geom_tail_tendsto (C := C) hr0 hr1
  have hev := hlim.eventually (gt_mem_nhds hε)
  exact Filter.Eventually.exists hev

/-- Limsup interface: mass bounded by every tail of a
summable majorant vanishes. -/
theorem mass_eq_zero_of_summable_tail {x : ℝ} {p : ℕ → ℝ}
    (hx : 0 ≤ x) (hp : ∀ n, 0 ≤ p n) (hsum : Summable p)
    (hbound : ∀ N : ℕ, x ≤ ∑' n : ℕ, p (n + N)) : x = 0 := by
  by_contra hne
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
  have htail : Filter.Tendsto (fun N : ℕ => ∑' n : ℕ, p (n + N))
      Filter.atTop (nhds 0) :=
    tendsto_sum_nat_add p
  have hev := htail.eventually (gt_mem_nhds hxpos)
  obtain ⟨N, hN⟩ := Filter.Eventually.exists hev
  exact absurd (hbound N) (not_le.mpr hN)

/-- Two-sided package: vanishing mass is the only mass
compatible with all geometric tails, and conversely zero
mass satisfies every nonnegative tail bound. -/
theorem mass_zero_iff {x C r : ℝ}
    (hx : 0 ≤ x) (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    x = 0 ↔ ∀ n : ℕ, x ≤ C * r ^ n := by
  constructor
  · intro h n
    rw [h]
    positivity
  · intro h
    exact mass_eq_zero_of_geom_tail hx hr0 hr1 h

end KilledGapTailCore
