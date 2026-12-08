import Collatz.Ledger.BasinDensityBridge

/-!
# Bounded-orbit density and divergence

Positive predecessor mass turns a single unbounded orbit into a positive
eventual fraction of unbounded starts. Boundedness allows every eventual cycle.
-/

namespace CollatzConjecture

open Filter Function Set
open scoped Topology

def HasBoundedOrbit (n : ℕ) : Prop :=
  ∃ B : ℕ, ∀ m : ℕ, collatzStep^[m] n ≤ B

def HasUnboundedOrbit (n : ℕ) : Prop :=
  ∀ B : ℕ, ∃ m : ℕ, B < collatzStep^[m] n

theorem hasUnboundedOrbit_iff_not_hasBoundedOrbit (n : ℕ) :
    HasUnboundedOrbit n ↔ ¬HasBoundedOrbit n := by
  classical
  simp [HasUnboundedOrbit, HasBoundedOrbit, not_le]

noncomputable def boundedOrbitFraction (N : ℕ) : ℝ :=
  positiveStartsFraction HasBoundedOrbit N

noncomputable def unboundedOrbitFraction (N : ℕ) : ℝ :=
  positiveStartsFraction HasUnboundedOrbit N

theorem boundedOrbitFraction_add_unboundedOrbitFraction {N : ℕ} (hN : 0 < N) :
    boundedOrbitFraction N + unboundedOrbitFraction N = 1 := by
  classical
  have hcard :
      ((Finset.range N).filter fun j => HasBoundedOrbit (j + 1)).card +
        ((Finset.range N).filter fun j => ¬HasBoundedOrbit (j + 1)).card = N := by
    simpa only [Finset.card_range] using
      (Finset.card_filter_add_card_filter_not (s := Finset.range N)
        (fun j => HasBoundedOrbit (j + 1)))
  simp only [boundedOrbitFraction, unboundedOrbitFraction, positiveStartsFraction,
    hasUnboundedOrbit_iff_not_hasBoundedOrbit]
  rw [← add_div, ← Nat.cast_add, hcard, div_self (by exact_mod_cast hN.ne')]

theorem hasUnboundedOrbit_iterate {n : ℕ} (h : HasUnboundedOrbit n) (i : ℕ) :
    HasUnboundedOrbit (collatzStep^[i] n) := by
  intro B
  let initialSum := ∑ j ∈ Finset.range i, collatzStep^[j] n
  obtain ⟨m, hm⟩ := h (max B initialSum)
  have him : i ≤ m := by
    by_contra! hmi
    have hprefix : collatzStep^[m] n ≤ initialSum :=
      Finset.single_le_sum
        (f := fun j => collatzStep^[j] n) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hmi)
    exact (not_lt_of_ge (hprefix.trans (le_max_right _ _))) hm
  refine ⟨m - i, ?_⟩
  rw [← iterate_add_apply, Nat.sub_add_cancel him]
  exact (le_max_left _ _).trans_lt hm

theorem predecessorFraction_le_unboundedOrbitFraction {a : ℕ} (ha : HasUnboundedOrbit a)
    (N : ℕ) : predecessorFraction a N ≤ unboundedOrbitFraction N := by
  apply positiveStartsFraction_mono
  intro n hn B
  obtain ⟨i, hi⟩ := hn
  obtain ⟨m, hm⟩ := ha B
  exact ⟨m + i, by rwa [iterate_add_apply, hi]⟩

/-- One positive unbounded orbit forces a positive lower fraction of unbounded starts. -/
theorem unboundedOrbitFraction_eventually_lower_bound (hpred : PositiveUnitPredecessorMass)
    {n : ℕ} (hn : 0 < n) (hu : HasUnboundedOrbit n) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, δ ≤ unboundedOrbitFraction N := by
  obtain ⟨δ, hδ, J, N₀, hmass⟩ := late_predecessorFraction_uniform_lower_bound hpred hn
  refine ⟨δ, hδ, N₀, fun N hN => ?_⟩
  exact (hmass J le_rfl N hN).trans
    (predecessorFraction_le_unboundedOrbitFraction (hasUnboundedOrbit_iterate hu J) N)

/-- Bounded starts have proportions arbitrarily close to one at arbitrarily large cutoffs. -/
def ArbitrarilyDenseBoundedOrbits : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N : ℕ,
    N₀ ≤ N ∧ 0 < N ∧ 1 - ε ≤ boundedOrbitFraction N

/-- Upper natural density one of bounded starts suffices to exclude divergence. -/
theorem noDivergentOrbit_of_arbitrarily_dense_boundedOrbits (hpred : PositiveUnitPredecessorMass)
    (hdense : ArbitrarilyDenseBoundedOrbits) : NoDivergentOrbit := by
  intro n hn
  change HasBoundedOrbit n
  by_contra hnb
  have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).2 hnb
  obtain ⟨δ, hδ, N₀, hmass⟩ := unboundedOrbitFraction_eventually_lower_bound hpred hn hu
  obtain ⟨N, hN, hN₀, hhigh⟩ := hdense (δ / 2) (by positivity) N₀
  linarith [hmass N hN, boundedOrbitFraction_add_unboundedOrbitFraction hN₀]

theorem boundedOrbitFraction_eq_one_of_noDivergentOrbit (h : NoDivergentOrbit)
    {N : ℕ} (hN : 0 < N) : boundedOrbitFraction N = 1 := by
  classical
  have hall : ∀ j : ℕ, HasBoundedOrbit (j + 1) := fun j => h (j + 1) (by omega)
  simp [boundedOrbitFraction, positiveStartsFraction, hall, hN.ne']

theorem not_noDivergentOrbit_iff_eventually_positive_unboundedOrbitFraction
    (hpred : PositiveUnitPredecessorMass) : ¬NoDivergentOrbit ↔
      ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, δ ≤ unboundedOrbitFraction N := by
  constructor
  · intro h
    unfold NoDivergentOrbit at h
    push Not at h
    obtain ⟨n, hn, hu⟩ := h
    exact unboundedOrbitFraction_eventually_lower_bound hpred hn hu
  · rintro ⟨δ, hδ, N₀, hmass⟩ h
    let N := max N₀ 1
    have hN : 0 < N := Nat.pos_of_ne_zero (by simp [N])
    linarith [hmass N (le_max_left _ _), boundedOrbitFraction_eq_one_of_noDivergentOrbit h hN,
      boundedOrbitFraction_add_unboundedOrbitFraction hN]

theorem noDivergentOrbit_iff_arbitrarily_dense_boundedOrbits
    (hpred : PositiveUnitPredecessorMass) : NoDivergentOrbit ↔ ArbitrarilyDenseBoundedOrbits := by
  refine ⟨?_, noDivergentOrbit_of_arbitrarily_dense_boundedOrbits hpred⟩
  intro h ε hε N₀
  have hN : 0 < max N₀ 1 := by omega
  exact ⟨max N₀ 1, le_max_left _ _, hN, by
    rw [boundedOrbitFraction_eq_one_of_noDivergentOrbit h hN]
    linarith⟩

theorem noDivergentOrbit_of_boundedOrbitFraction_tendsto_one (hpred : PositiveUnitPredecessorMass)
    (hlim : Tendsto boundedOrbitFraction atTop (𝓝 1)) : NoDivergentOrbit := by
  apply noDivergentOrbit_of_arbitrarily_dense_boundedOrbits hpred
  intro ε hε N₀
  have hnear : ∀ᶠ N in atTop, 1 - ε < boundedOrbitFraction N :=
    hlim.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨N, hfar, hnearN⟩ := ((eventually_ge_atTop (max N₀ 1)).and hnear).exists
  exact ⟨N, by omega, by omega, hnearN.le⟩

#print axioms hasUnboundedOrbit_iff_not_hasBoundedOrbit
#print axioms boundedOrbitFraction_add_unboundedOrbitFraction
#print axioms hasUnboundedOrbit_iterate
#print axioms predecessorFraction_le_unboundedOrbitFraction
#print axioms unboundedOrbitFraction_eventually_lower_bound
#print axioms noDivergentOrbit_of_arbitrarily_dense_boundedOrbits
#print axioms boundedOrbitFraction_eq_one_of_noDivergentOrbit
#print axioms not_noDivergentOrbit_iff_eventually_positive_unboundedOrbitFraction
#print axioms noDivergentOrbit_iff_arbitrarily_dense_boundedOrbits
#print axioms noDivergentOrbit_of_boundedOrbitFraction_tendsto_one

end CollatzConjecture
