import Mathlib

/-!
# Killed-gap measure: Hausdorff cover-cost interface, slice 8

Part `lean-694b54315283`, staged remainder after
`KilledGapBorelCantelliCore` landed (note `n-44e7a0cc79`).

Cover-cost interface: Hausdorff-style cover cost
`∑ i, (d i) ^ s` is monotone in each diameter, scales
homogeneously when all diameters scale, splits over a
disjoint union of covers, and vanishes on the empty cover.
No concrete cover of the affine-merger exceptional set is
constructed here, and the critical exponent is not proved.

Explicit remaining, not proved here: Doob cylinder
instantiation, Azuma verification, Borel-Cantelli/Hausdorff
identification for the exceptional set, and the exact
critical value `1 / 2`.  Collatz is not proved.
-/

namespace KilledGapCoverCore

/-- Cover cost is monotone in the diameters. -/
theorem cover_mono {ι : Type*} (t : Finset ι) {d e : ι → ℝ}
    {s : ℝ} (hs : 0 ≤ s) (hd : ∀ i ∈ t, 0 ≤ d i)
    (hde : ∀ i ∈ t, d i ≤ e i) :
    ∑ i ∈ t, (d i) ^ s ≤ ∑ i ∈ t, (e i) ^ s :=
  Finset.sum_le_sum fun i hi =>
    Real.rpow_le_rpow (hd i hi) (hde i hi) hs

/-- Cover cost scales homogeneously. -/
theorem cover_scale {ι : Type*} (t : Finset ι) {d : ι → ℝ}
    {c s : ℝ} (hc : 0 ≤ c) (hd : ∀ i ∈ t, 0 ≤ d i) :
    ∑ i ∈ t, (c * d i) ^ s = c ^ s * ∑ i ∈ t, (d i) ^ s := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi =>
    Real.mul_rpow hc (hd i hi)

/-- Cover cost splits over a disjoint union of covers. -/
theorem cover_union {ι : Type*} [DecidableEq ι]
    (t u : Finset ι) (hdisj : Disjoint t u) {d : ι → ℝ} {s : ℝ} :
    ∑ i ∈ t ∪ u, (d i) ^ s
      = (∑ i ∈ t, (d i) ^ s) + ∑ i ∈ u, (d i) ^ s :=
  Finset.sum_union hdisj

/-- Empty cover has zero cost. -/
theorem cover_empty {s : ℝ} :
    ∑ i ∈ (∅ : Finset ℕ), ((i : ℝ)) ^ s = 0 := by simp

/-- A cover with all diameters at most `δ` and `n` sets has
cost at most `n * δ ^ s`. -/
theorem cover_bound {ι : Type*} (t : Finset ι) {d : ι → ℝ}
    {δ s : ℝ} (hs : 0 ≤ s) (hd : ∀ i ∈ t, 0 ≤ d i)
    (hδ : ∀ i ∈ t, d i ≤ δ) :
    ∑ i ∈ t, (d i) ^ s ≤ t.card * δ ^ s := by
  have h : ∑ i ∈ t, (d i) ^ s ≤ ∑ _i ∈ t, δ ^ s :=
    Finset.sum_le_sum fun i hi =>
      Real.rpow_le_rpow (hd i hi) (hδ i hi) hs
  simpa using h

/-- Refining every diameter by factor `c ≤ 1` does not
increase cover cost. -/
theorem cover_refine {ι : Type*} (t : Finset ι) {d : ι → ℝ}
    {c s : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hs : 0 ≤ s)
    (hd : ∀ i ∈ t, 0 ≤ d i) :
    ∑ i ∈ t, (c * d i) ^ s ≤ ∑ i ∈ t, (d i) ^ s := by
  rw [cover_scale t hc0 hd]
  have hsum : 0 ≤ ∑ i ∈ t, (d i) ^ s :=
    Finset.sum_nonneg fun i hi =>
      Real.rpow_nonneg (hd i hi) s
  have hc : c ^ s ≤ 1 := by
    calc c ^ s ≤ (1 : ℝ) ^ s :=
          Real.rpow_le_rpow hc0 hc1 hs
      _ = 1 := Real.one_rpow s
  nlinarith [hsum, hc, Real.rpow_nonneg hc0 s]

end KilledGapCoverCore
