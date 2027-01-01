import Mathlib

/-!
# Signed seed: donor-decay interface, slice 7

Part `lean-3df49b84d0fd`, staged remainder after the
contraction/cofactor slice.  Donor-decay interface: a donor
ratio below one decays geometrically below any threshold;
total donor contribution over a finite horizon is bounded
by the geometric series; margin survives a donor fee that
is a fraction of the margin.  Concrete seed/donor values
are not proved here.

Explicit remaining, not proved here: `H ≥ 4m` CRT
instantiation, seed/donor verification, Source guard, and
the H1 cofinal purchase toward `noDivergentOrbit` /
`noNontrivialCycle`.  Collatz is not proved.
-/

namespace SignedSeedDonorCore

/-- Donor contribution decays below any positive threshold. -/
theorem donor_below {r x ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hx : 0 < x) (hε : 0 < ε) : ∃ n : ℕ, r ^ n * x < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hx) hr1
  refine ⟨n, ?_⟩
  have h := (lt_div_iff₀ hx).mp hn
  linarith [h]

/-- Finite-horizon donor total is bounded by the geometric
series bound when the ratio is below one. -/
theorem donor_total_bound {r x : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hx : 0 ≤ x) (n : ℕ) :
    (∑ k ∈ Finset.range n, r ^ k * x) * (1 - r) ≤ x := by
  have hgeom : (∑ k ∈ Finset.range n, r ^ k) * (r - 1)
      = r ^ n - 1 := geom_sum_mul r n
  have hsum : ∑ k ∈ Finset.range n, r ^ k * x
      = (∑ k ∈ Finset.range n, r ^ k) * x := by
    rw [Finset.sum_mul]
  rw [hsum]
  have hrpow : 0 ≤ r ^ n := pow_nonneg hr0 n
  nlinarith [hgeom, hrpow, hx, hr1]

/-- Margin survives a donor fee that is at most a fraction
of the margin. -/
theorem margin_survives_fee {w m f q : ℝ} (hm : 0 < m)
    (hw : m ≤ w) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hf : f ≤ q * m) :
    (1 - q) * m ≤ w - f := by nlinarith

/-- Two donors with ratios below one: the smaller ratio
decays at least as fast at every horizon. -/
theorem donor_ratio_mono {r s : ℝ} (hr0 : 0 ≤ r) (hrs : r ≤ s)
    (n : ℕ) : r ^ n ≤ s ^ n :=
  pow_le_pow_left₀ hr0 hrs n

/-- Donor fee split across two donors stays within the
margin when each part does. -/
theorem fee_split {m f g : ℝ} (hf : f ≤ m / 2) (hg : g ≤ m / 2) :
    f + g ≤ m := by linarith

end SignedSeedDonorCore
