import Collatz.Community.Ledger.DivergenceTailFiltration
import Collatz.Community.Ledger.AllProgressionDensity

/-!
# Decoupled progression zero-one laws for `NoDivergentOrbit` and `NoNontrivialCycle`

Previously, `AllProgressionDensity.every_progression_admissible` entangled cycles and divergence
by applying `every_class_lower_density` only to `¬ ReachesOne`. Here we decouple the two open
steps completely across **every** arithmetic progression `n ≡ A (mod B)` (`B > 0`), in both
natural density and logarithmic (harmonic) density:

1. **Divergence progression zero-one law (`unbounded_every_class_lower_density`,
   `noDivergentOrbit_iff_progression_admissible`, `eventual_harmonic_unbounded_class_lower`,
   `noDivergentOrbit_of_progression_harmonic_small`):**
   A single unbounded orbit forces positive lower natural and logarithmic density of
   `HasUnboundedOrbit` in *every* arithmetic progression. Conversely, bounded orbits having
   upper relative density 1 (natural or logarithmic) inside *any single* arithmetic progression
   (such as Row 224 `244 + 576t`, Row 314 `82 + 288h`, TowerJump `16u - 1`, or OneFamily
   `10 + 144k`) implies `NoDivergentOrbit` for all positive integers.
2. **Progression-restricted Tao finite-visit criterion (`noDivergentOrbit_of_progression_tao_visitsLeCount`,
   `noDivergentOrbit_of_progression_liminf`):**
   Upgrading Tao's 1-visit bound to `M + 1` visits to `[1, M]` (or `LimInfLe M`) inside *one*
   arithmetic progression suffices for global `NoDivergentOrbit`.
3. **Cycle progression zero-one law (`cycleTrapped_every_class_lower_density`,
   `noNontrivialCycle_iff_progression_admissible`, `eventual_harmonic_cycleTrapped_class_lower`,
   `noNontrivialCycle_of_progression_harmonic_small`):**
   A single nontrivial cycle forces positive lower natural and logarithmic density of
   `CycleTrapped n := HasBoundedOrbit n ∧ ¬ ReachesOne n` in *every* arithmetic progression.
   Conversely, cofinal vanishing of `CycleTrapped` in *any single* progression implies
   `NoNontrivialCycle`.
-/

namespace CollatzConjecture.ProgressionDecoupling

open Filter Finset Function
open DivergenceTailFiltration
open SampledClass (classCount classCount_eq_zero_of_forall_not)
open AllProgressionTransport (every_class_lower_density)

attribute [local instance] Classical.propDecidable

private theorem classCount_mono_pred {P Q : ℕ → Prop}
    (h : ∀ n, 0 < n → P n → Q n) (B A N : ℕ) :
    classCount P B A N ≤ classCount Q B A N := by
  unfold classCount
  apply Finset.card_le_card_of_injOn id
  · intro n hn
    rw [mem_coe, mem_filter, mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.1, h n (by omega) hn.2.2⟩
  · intro x _ y _ hxy
    exact hxy

private theorem classCount_eq_sum_indicator (P : ℕ → Prop) (B A N : ℕ) :
    (classCount P B A N : ℝ) =
      ∑ k ∈ Icc 1 N, (if k % B = A % B ∧ P k then (1 : ℝ) else 0) := by
  unfold classCount
  rw [Finset.sum_boole]

private theorem eventual_harmonic_class_lower {P : ℕ → Prop} {B A : ℕ}
    {η : ℝ} (hη : 0 < η) {N₁ : ℕ}
    (h : ∀ N ≥ N₁, η * N ≤ (classCount P B A N : ℝ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N in atTop,
      ε * harmonicSum (fun _ => 1) N ≤
        harmonicIndicatorSum (fun n => n % B = A % B ∧ P n) N := by
  have hmean : ∀ᶠ N in atTop,
      η ≤ (∑ k ∈ Icc 1 N, (if k % B = A % B ∧ P k then (1 : ℝ) else 0)) / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop (max N₁ 1)] with N hN
    have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
    have hNpos : (0 : ℝ) < N := by
      have : 1 ≤ N := (le_max_right _ _).trans hN
      exact_mod_cast (show 0 < N by omega)
    rw [← classCount_eq_sum_indicator]
    exact (le_div_iff₀ hNpos).mpr (h N hN1)
  obtain ⟨C, hC⟩ := eventual_harmonicSum_lower_of_cesaro_lower hmean
  have hlarge := tendsto_harmonicSum_one_atTop.eventually_ge_atTop (C / (η / 2))
  refine ⟨η / 2, by positivity, ?_⟩
  filter_upwards [hC, hlarge] with N hN hHN
  have hle := (div_le_iff₀ (show 0 < η / 2 by positivity)).1 hHN
  have heq : harmonicIndicatorSum (fun n => n % B = A % B ∧ P n) N =
      harmonicSum (fun k => if k % B = A % B ∧ P k then (1 : ℝ) else 0) N := by
    unfold harmonicIndicatorSum harmonicSum
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k % B = A % B ∧ P k <;> simp [hk]
  rw [heq]
  linarith only [hN, hle]

/-! ## Section 1: Decoupled divergence progression zero-one laws -/

/-- One positive unbounded orbit forces positive lower natural density of `HasUnboundedOrbit`
in every arithmetic progression `n ≡ A (mod B)` (`B > 0`). -/
theorem unbounded_every_class_lower_density {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hu : HasUnboundedOrbit n₀) (B A : ℕ) (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁,
      η * N ≤ (classCount HasUnboundedOrbit B A N : ℝ) := by
  obtain ⟨δ, hδ, N₀, h⟩ :=
    unboundedOrbitFraction_eventually_lower_bound positiveUnitPredecessorMass_fromMazur hn₀ hu
  exact every_class_lower_density (P := HasUnboundedOrbit)
    (fun x => (hasUnboundedOrbit_collatzStep x).symm) hδ h B A hB

/-- One positive unbounded orbit forces positive eventual logarithmic (harmonic) density of
`HasUnboundedOrbit` inside every arithmetic progression `n ≡ A (mod B)` (`B > 0`). -/
theorem eventual_harmonic_unbounded_class_lower {n₀ : ℕ} (hn₀ : 0 < n₀)
    (hu : HasUnboundedOrbit n₀) (B A : ℕ) (hB : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N in atTop,
      ε * harmonicSum (fun _ => 1) N ≤
        harmonicIndicatorSum (fun n => n % B = A % B ∧ HasUnboundedOrbit n) N := by
  obtain ⟨η, hη, N₁, h⟩ := unbounded_every_class_lower_density hn₀ hu B A hB
  exact eventual_harmonic_class_lower hη h

/-- **Divergence progression admissibility:** `NoDivergentOrbit` holds iff `HasUnboundedOrbit`
has lower density `0` inside *any single* arithmetic progression `n ≡ A (mod B)` (`B > 0`). -/
theorem noDivergentOrbit_iff_progression_admissible (B A : ℕ) (hB : 0 < B) :
    (∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (classCount HasUnboundedOrbit B A N : ℝ) < ε * N) ↔
    NoDivergentOrbit := by
  constructor
  · intro hsmall n hn
    change HasBoundedOrbit n
    by_contra hnb
    have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).mpr hnb
    obtain ⟨η, hη, N₁, h⟩ := unbounded_every_class_lower_density hn hu B A hB
    obtain ⟨N, hN, hlt⟩ := hsmall η hη N₁
    exact absurd (h N hN) (not_le.mpr hlt)
  · intro hall ε hε N₀
    refine ⟨N₀ + 1, by omega, ?_⟩
    have h0 : classCount HasUnboundedOrbit B A (N₀ + 1) = 0 :=
      classCount_eq_zero_of_forall_not (P := HasUnboundedOrbit)
        (fun n hn hu => (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).mp hu (hall n hn))
    rw [h0]
    have hpos : (0 : ℝ) < ε * ((N₀ + 1 : ℕ) : ℝ) := by positivity
    simpa using hpos

/-- Cofinal vanishing of the logarithmic density of `HasUnboundedOrbit` in *any single*
arithmetic progression implies `NoDivergentOrbit`. -/
theorem noDivergentOrbit_of_progression_harmonic_small (B A : ℕ) (hB : 0 < B)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      harmonicIndicatorSum (fun n => n % B = A % B ∧ HasUnboundedOrbit n) N <
        ε * harmonicSum (fun _ => 1) N) :
    NoDivergentOrbit := by
  intro n hn
  change HasBoundedOrbit n
  by_contra hnb
  have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).mpr hnb
  obtain ⟨ε, hε, he⟩ := eventual_harmonic_unbounded_class_lower hn hu B A hB
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp he
  obtain ⟨N, hN, hlt⟩ := hsmall ε hε N₀
  exact (not_lt_of_ge (hN₀ N hN)) hlt

/-- **Progression-restricted Tao multi-visit criterion:** if inside *one* progression
`n ≡ A (mod B)`, for every `ε > 0` there is `M` such that `VisitsLeCount M (M + 1)` misses
fewer than `ε * N` integers cofinally, then `NoDivergentOrbit` holds globally. -/
theorem noDivergentOrbit_of_progression_tao_visitsLeCount (B A : ℕ) (hB : 0 < B)
    (h : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (classCount (fun n => ¬ VisitsLeCount M (M + 1) n) B A N : ℝ) < ε * N) :
    NoDivergentOrbit := by
  apply (noDivergentOrbit_iff_progression_admissible B A hB).mp
  intro ε hε N₀
  obtain ⟨M, hM⟩ := h ε hε
  obtain ⟨N, hN, hlt⟩ := hM N₀
  refine ⟨N, hN, lt_of_le_of_lt ?_ hlt⟩
  have hle : classCount HasUnboundedOrbit B A N ≤
      classCount (fun n => ¬ VisitsLeCount M (M + 1) n) B A N :=
    classCount_mono_pred (fun n hn hu hv =>
      (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).mp hu
        (hasBoundedOrbit_of_visitsLeCount hn hv)) B A N
  exact_mod_cast hle

/-- **Progression-restricted `LimInfLe` criterion:** same for `LimInfLe M` inside one
arithmetic progression. -/
theorem noDivergentOrbit_of_progression_liminf (B A : ℕ) (hB : 0 < B)
    (h : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (classCount (fun n => ¬ LimInfLe M n) B A N : ℝ) < ε * N) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_progression_tao_visitsLeCount B A hB
  intro ε hε
  obtain ⟨M, hM⟩ := h ε hε
  refine ⟨M, fun N₀ => ?_⟩
  obtain ⟨N, hN, hlt⟩ := hM N₀
  refine ⟨N, hN, lt_of_le_of_lt ?_ hlt⟩
  have hle : classCount (fun n => ¬ VisitsLeCount M (M + 1) n) B A N ≤
      classCount (fun n => ¬ LimInfLe M n) B A N :=
    classCount_mono_pred (fun _ _ hnv hl => hnv (visitsLeCount_of_limInfLe hl (M + 1))) B A N
  exact_mod_cast hle

/-! ## Section 2: Decoupled cycle progression zero-one laws -/

/-- One nontrivial cycle forces positive lower natural density of `CycleTrapped` in every
arithmetic progression `n ≡ A (mod B)` (`B > 0`). -/
theorem cycleTrapped_every_class_lower_density {n₀ : ℕ} (hn₀ : 0 < n₀)
    (ht : CycleTrapped n₀) (B A : ℕ) (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁,
      η * N ≤ (classCount CycleTrapped B A N : ℝ) := by
  obtain ⟨δ, hδ, N₀, h⟩ := cycleTrappedFraction_eventually_lower_bound hn₀ ht
  exact every_class_lower_density (P := CycleTrapped)
    (fun x => (cycleTrapped_collatzStep x).symm) hδ h B A hB

/-- One nontrivial cycle forces positive eventual logarithmic density of `CycleTrapped`
inside every arithmetic progression `n ≡ A (mod B)` (`B > 0`). -/
theorem eventual_harmonic_cycleTrapped_class_lower {n₀ : ℕ} (hn₀ : 0 < n₀)
    (ht : CycleTrapped n₀) (B A : ℕ) (hB : 0 < B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N in atTop,
      ε * harmonicSum (fun _ => 1) N ≤
        harmonicIndicatorSum (fun n => n % B = A % B ∧ CycleTrapped n) N := by
  obtain ⟨η, hη, N₁, h⟩ := cycleTrapped_every_class_lower_density hn₀ ht B A hB
  exact eventual_harmonic_class_lower hη h

/-- **Cycle progression admissibility:** `NoNontrivialCycle` holds iff `CycleTrapped` has
lower density `0` inside *any single* arithmetic progression `n ≡ A (mod B)` (`B > 0`). -/
theorem noNontrivialCycle_iff_progression_admissible (B A : ℕ) (hB : 0 < B) :
    (∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (classCount CycleTrapped B A N : ℝ) < ε * N) ↔
    NoNontrivialCycle := by
  constructor
  · intro hsmall
    rw [noNontrivialCycle_iff_forall_not_cycleTrapped]
    intro n hn ht
    obtain ⟨η, hη, N₁, h⟩ := cycleTrapped_every_class_lower_density hn ht B A hB
    obtain ⟨N, hN, hlt⟩ := hsmall η hη N₁
    exact absurd (h N hN) (not_le.mpr hlt)
  · intro hc ε hε N₀
    refine ⟨N₀ + 1, by omega, ?_⟩
    have h0 : classCount CycleTrapped B A (N₀ + 1) = 0 :=
      classCount_eq_zero_of_forall_not (P := CycleTrapped)
        (noNontrivialCycle_iff_forall_not_cycleTrapped.mp hc)
    rw [h0]
    have hpos : (0 : ℝ) < ε * ((N₀ + 1 : ℕ) : ℝ) := by positivity
    simpa using hpos

/-- Cofinal vanishing of the logarithmic density of `CycleTrapped` in *any single*
arithmetic progression implies `NoNontrivialCycle`. -/
theorem noNontrivialCycle_of_progression_harmonic_small (B A : ℕ) (hB : 0 < B)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      harmonicIndicatorSum (fun n => n % B = A % B ∧ CycleTrapped n) N <
        ε * harmonicSum (fun _ => 1) N) :
    NoNontrivialCycle := by
  rw [noNontrivialCycle_iff_forall_not_cycleTrapped]
  intro n hn ht
  obtain ⟨ε, hε, he⟩ := eventual_harmonic_cycleTrapped_class_lower hn ht B A hB
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp he
  obtain ⟨N, hN, hlt⟩ := hsmall ε hε N₀
  exact (not_lt_of_ge (hN₀ N hN)) hlt

/-! ## Section 3: Explicit specializations to the campaign's active progressions -/

/-- Row 224 progression (`244 + 576t`): vanishing divergence density here suffices globally. -/
theorem row224_progression_noDivergentOrbit :
    (∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (classCount HasUnboundedOrbit 576 244 N : ℝ) < ε * N) ↔ NoDivergentOrbit :=
  noDivergentOrbit_iff_progression_admissible 576 244 (by decide)

/-- Row 314 progression (`82 + 288h`): vanishing divergence density here suffices globally. -/
theorem row314_progression_noDivergentOrbit :
    (∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (classCount HasUnboundedOrbit 288 82 N : ℝ) < ε * N) ↔ NoDivergentOrbit :=
  noDivergentOrbit_iff_progression_admissible 288 82 (by decide)

/-- Level-4 binary tower progression (`16u - 1 ≡ 15 mod 16`): vanishing divergence density suffices. -/
theorem towerJump_progression_noDivergentOrbit :
    (∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (classCount HasUnboundedOrbit 16 15 N : ℝ) < ε * N) ↔ NoDivergentOrbit :=
  noDivergentOrbit_iff_progression_admissible 16 15 (by decide)

/-- One-family progression (`10 + 144k`): vanishing divergence density here suffices globally. -/
theorem oneFamily_progression_noDivergentOrbit :
    (∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (classCount HasUnboundedOrbit 144 10 N : ℝ) < ε * N) ↔ NoDivergentOrbit :=
  noDivergentOrbit_iff_progression_admissible 144 10 (by decide)

#print axioms unbounded_every_class_lower_density
#print axioms eventual_harmonic_unbounded_class_lower
#print axioms noDivergentOrbit_iff_progression_admissible
#print axioms noDivergentOrbit_of_progression_harmonic_small
#print axioms noDivergentOrbit_of_progression_tao_visitsLeCount
#print axioms noDivergentOrbit_of_progression_liminf
#print axioms cycleTrapped_every_class_lower_density
#print axioms eventual_harmonic_cycleTrapped_class_lower
#print axioms noNontrivialCycle_iff_progression_admissible
#print axioms noNontrivialCycle_of_progression_harmonic_small
#print axioms row224_progression_noDivergentOrbit
#print axioms row314_progression_noDivergentOrbit
#print axioms towerJump_progression_noDivergentOrbit
#print axioms oneFamily_progression_noDivergentOrbit

end CollatzConjecture.ProgressionDecoupling
