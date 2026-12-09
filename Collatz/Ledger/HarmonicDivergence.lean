import Collatz.Ledger.BoundedOrbitDensity
import Collatz.Ledger.HarmonicAnnuli

/-! # A logarithmic-density criterion for excluding divergent orbits -/

namespace CollatzConjecture

open Filter Finset

/-- The indicator of starts whose orbit is unbounded. -/
noncomputable def unboundedOrbitMark (n : ℕ) : ℝ := by
  classical
  exact if HasUnboundedOrbit n then 1 else 0

private theorem unboundedOrbitFraction_eq_average (N : ℕ) :
    unboundedOrbitFraction N = (∑ n ∈ Icc 1 N, unboundedOrbitMark n) / (N : ℝ) := by
  classical
  have hsum : (∑ i ∈ range N, unboundedOrbitMark (i + 1)) =
      ∑ n ∈ Icc 1 N, unboundedOrbitMark n := by
    apply Finset.sum_bij (fun i _ => i + 1)
    · intro i hi
      have hi' := mem_range.mp hi
      exact mem_Icc.mpr (by omega)
    · intro i _ j _ hij
      omega
    · intro n hn
      have hn' := mem_Icc.mp hn
      exact ⟨n - 1, mem_range.mpr (by omega), by omega⟩
    · intro i _
      rfl
  rw [← hsum]
  simp [unboundedOrbitFraction, positiveStartsFraction, unboundedOrbitMark]

/-- A single unbounded orbit forces an eventual positive logarithmic fraction of
unbounded starts, assuming positive lower predecessor density. -/
theorem eventual_harmonic_unbounded_lower (hpred : PositiveUnitPredecessorMass)
    {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N in atTop,
      ε * harmonicSum (fun _ => 1) N ≤ harmonicSum unboundedOrbitMark N := by
  obtain ⟨δ, hδ, N₀, hN₀⟩ := unboundedOrbitFraction_eventually_lower_bound hpred hn hu
  have hmean : ∀ᶠ N in atTop, δ ≤ (∑ n ∈ Icc 1 N, unboundedOrbitMark n) / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    rw [← unboundedOrbitFraction_eq_average]
    exact hN₀ N hN
  obtain ⟨C, hC⟩ := eventual_harmonicSum_lower_of_cesaro_lower hmean
  have hlarge := tendsto_harmonicSum_one_atTop.eventually_ge_atTop (C / (δ / 2))
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [hC, hlarge] with N hN hHN
  have hle := (div_le_iff₀ (show 0 < δ / 2 by positivity)).1 hHN
  linarith only [hN, hle]

/-- Logarithmic mass of unbounded starts tending to zero along cofinal cutoffs is enough. -/
theorem noDivergentOrbit_of_arbitrarily_small_harmonic_unbounded
    (hpred : PositiveUnitPredecessorMass)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      harmonicSum unboundedOrbitMark N < ε * harmonicSum (fun _ => 1) N) :
    NoDivergentOrbit := by
  intro n hn
  change HasBoundedOrbit n
  by_contra hnb
  have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hnb
  obtain ⟨ε, hε, he⟩ := eventual_harmonic_unbounded_lower hpred hn hu
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 he
  obtain ⟨N, hN, hNsmall⟩ := hsmall ε hε N₀
  exact (not_lt_of_ge (hN₀ N hN)) hNsmall

#print axioms eventual_harmonicSum_lower_of_cesaro_lower
#print axioms tendsto_harmonicSum_one_atTop
#print axioms eventual_harmonic_unbounded_lower
#print axioms noDivergentOrbit_of_arbitrarily_small_harmonic_unbounded

end CollatzConjecture
