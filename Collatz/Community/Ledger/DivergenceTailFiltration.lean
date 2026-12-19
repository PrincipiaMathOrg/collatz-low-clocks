import Collatz.Ledger.BoundedOrbitDensity
import Collatz.Ledger.HarmonicDivergence
import Collatz.Ledger.MazurPredecessorDensity
import Collatz.Ledger.LastExit

/-!
# Quantitative tail-minimum filtration and decoupled density criteria

Breaks out of universal boolean `P`-constancy by introducing the tail-minimum filtration
`LimInfLe M n` (`∀ k, ∃ m ≥ k, collatzStep^[m] n ≤ M`) and finite multi-visit counts
`VisitsLeCount M K n`, and proves:

1. **Exact dynamical characterizations** (for both `collatzStep` and `shortcutStep`):
   * `hasUnboundedOrbit_iff_tendsto_atTop`: an orbit is unbounded iff it tends to `+∞`.
   * `hasBoundedOrbit_of_visitsLeCount`: visiting `[1, M]` at least `M + 1` distinct times
     (a purely finite-time existential event) already forces `HasBoundedOrbit`.
   * `limInfLe_iff_reaches_cycle_le`: `LimInfLe M n` holds iff `n` enters a positive cycle
     with minimum `≤ M`.
   * `hasBoundedOrbit_iff_exists_limInfLe`: `HasBoundedOrbit n ↔ ∃ M ≥ 1, LimInfLe M n`.
   * `limInfLe_one_iff_reachesOne`: `LimInfLe 1 n ↔ ReachesOne n`.
2. **Exact Tao-to-`NoDivergentOrbit` bridge (unconditional via landed Mazur):**
   * `noDivergentOrbit_of_tao_visitsLeCount_harmonic` / `_natural`: upgrading Tao's
     "1 visit to `[1, M]`" (`∀ ε > 0, ∃ M`, density `≥ 1 - ε`) to "`M + 1` visits to `[1, M]`"
     with the *exact same* quantifier order `∀ ε > 0, ∃ M` (even on upper density) implies
     `NoDivergentOrbit`.
   * `noDivergentOrbit_of_tao_liminf_harmonic` / `_natural`: same for `LimInfLe M`.
   * `exists_unbounded_le_of_harmonic_visits`: quantitative ceiling on the least unbounded orbit
     when single visits to `[1, M]` exceed the complement of the unbounded harmonic mass.
3. **Decoupled `NoNontrivialCycle` density laws (unconditional via landed Mazur):**
   * `cycleTrappedFraction_eventually_lower_bound`, `eventual_harmonic_cycleTrapped_lower`:
     a single nontrivial cycle forces positive lower natural and logarithmic density of
     `CycleTrapped n := HasBoundedOrbit n ∧ ¬ ReachesOne n`.
   * `noNontrivialCycle_iff_arbitrarily_dense_cycleFree` and
     `noNontrivialCycle_of_arbitrarily_small_harmonic_cycleTrapped`.
-/

namespace CollatzConjecture.DivergenceTailFiltration

open Filter Finset Function
open scoped Topology

/-- The orbit of `n` visits `[0, M]` infinitely often (`liminf ≤ M`). -/
def LimInfLe (M n : ℕ) : Prop :=
  ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ collatzStep^[m] n ≤ M

/-- The orbit of `n` visits `[0, M]` at least once (`Col_min(n) ≤ M`). -/
def VisitsLe (M n : ℕ) : Prop :=
  ∃ m : ℕ, collatzStep^[m] n ≤ M

/-- The orbit of `n` visits `[0, M]` at least `K` distinct times (purely finite-time). -/
def VisitsLeCount (M K n : ℕ) : Prop :=
  ∃ S : Finset ℕ, S.card = K ∧ ∀ m ∈ S, collatzStep^[m] n ≤ M

/-- Bounded orbits that never reach `1` (trapped in a nontrivial cycle). -/
def CycleTrapped (n : ℕ) : Prop :=
  HasBoundedOrbit n ∧ ¬ ReachesOne n

/-- Every bounded orbit reaches `1` (negation of `CycleTrapped`). -/
def CycleFree (n : ℕ) : Prop :=
  HasBoundedOrbit n → ReachesOne n

/-! ## Section 1: Invariance under `collatzStep` and `shortcutStep` -/

theorem collatzStep_of_shortcutStep (n : ℕ) :
    shortcutStep n = collatzStep n ∨ shortcutStep n = collatzStep^[2] n := by
  by_cases h : Even n
  · left
    simp [shortcutStep, collatzStep, h]
  · right
    have h1 : collatzStep n = 3 * n + 1 := by simp [collatzStep, h]
    have hodd : n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp h)
    have hev : Even (3 * n + 1) := by rw [Nat.even_iff]; omega
    rw [show (2 : ℕ) = 1 + 1 from rfl, iterate_succ_apply', iterate_one, h1]
    simp [shortcutStep, collatzStep, h, hev]

theorem invariant_shortcut_of_collatz {P : ℕ → Prop}
    (h : ∀ n, P n ↔ P (collatzStep n)) (n : ℕ) :
    P n ↔ P (shortcutStep n) := by
  rcases collatzStep_of_shortcutStep n with h1 | h2
  · rw [h1]; exact h n
  · rw [h2, show (2 : ℕ) = 1 + 1 from rfl, iterate_succ_apply', iterate_one]
    exact (h n).trans (h (collatzStep n))

theorem hasBoundedOrbit_collatzStep (n : ℕ) :
    HasBoundedOrbit n ↔ HasBoundedOrbit (collatzStep n) := by
  constructor
  · rintro ⟨B, hB⟩
    exact ⟨B, fun m => by rw [← iterate_succ_apply]; exact hB (m + 1)⟩
  · rintro ⟨B, hB⟩
    refine ⟨max n B, fun m => ?_⟩
    cases m with
    | zero => exact le_max_left _ _
    | succ m =>
      rw [iterate_succ_apply]
      exact le_max_of_le_right (hB m)

theorem hasBoundedOrbit_shortcutStep (n : ℕ) :
    HasBoundedOrbit n ↔ HasBoundedOrbit (shortcutStep n) :=
  invariant_shortcut_of_collatz hasBoundedOrbit_collatzStep n

theorem hasUnboundedOrbit_collatzStep (n : ℕ) :
    HasUnboundedOrbit n ↔ HasUnboundedOrbit (collatzStep n) := by
  rw [hasUnboundedOrbit_iff_not_hasBoundedOrbit, hasUnboundedOrbit_iff_not_hasBoundedOrbit]
  exact not_congr (hasBoundedOrbit_collatzStep n)

theorem hasUnboundedOrbit_shortcutStep (n : ℕ) :
    HasUnboundedOrbit n ↔ HasUnboundedOrbit (shortcutStep n) :=
  invariant_shortcut_of_collatz hasUnboundedOrbit_collatzStep n

theorem reachesOne_collatzStep (n : ℕ) :
    ReachesOne n ↔ ReachesOne (collatzStep n) :=
  (reachesOne_iff_iterate 1 n).symm

theorem reachesOne_shortcutStep (n : ℕ) :
    ReachesOne n ↔ ReachesOne (shortcutStep n) :=
  invariant_shortcut_of_collatz reachesOne_collatzStep n

theorem cycleTrapped_collatzStep (n : ℕ) :
    CycleTrapped n ↔ CycleTrapped (collatzStep n) :=
  and_congr (hasBoundedOrbit_collatzStep n) (not_congr (reachesOne_collatzStep n))

theorem cycleTrapped_shortcutStep (n : ℕ) :
    CycleTrapped n ↔ CycleTrapped (shortcutStep n) :=
  invariant_shortcut_of_collatz cycleTrapped_collatzStep n

theorem cycleFree_iff_not_cycleTrapped (n : ℕ) :
    CycleFree n ↔ ¬ CycleTrapped n := by
  classical
  unfold CycleFree CycleTrapped
  tauto

theorem cycleFree_collatzStep (n : ℕ) :
    CycleFree n ↔ CycleFree (collatzStep n) :=
  imp_congr (hasBoundedOrbit_collatzStep n) (reachesOne_collatzStep n)

theorem cycleFree_shortcutStep (n : ℕ) :
    CycleFree n ↔ CycleFree (shortcutStep n) :=
  invariant_shortcut_of_collatz cycleFree_collatzStep n

theorem limInfLe_collatzStep (M n : ℕ) :
    LimInfLe M n ↔ LimInfLe M (collatzStep n) := by
  constructor
  · intro h k
    obtain ⟨m, hm, hle⟩ := h (k + 1)
    refine ⟨m - 1, by omega, ?_⟩
    rw [← iterate_succ_apply, show (m - 1).succ = m by omega]
    exact hle
  · intro h k
    obtain ⟨m, hm, hle⟩ := h k
    exact ⟨m + 1, by omega, by rwa [iterate_succ_apply]⟩

theorem limInfLe_shortcutStep (M n : ℕ) :
    LimInfLe M n ↔ LimInfLe M (shortcutStep n) :=
  invariant_shortcut_of_collatz (limInfLe_collatzStep M) n

theorem hasBoundedOrbit_one : HasBoundedOrbit 1 :=
  ⟨4, fun m => by rcases iterate_one_mem m with h | h | h <;> omega⟩

theorem limInfLe_one_of_pos {M : ℕ} (hM : 1 ≤ M) : LimInfLe M 1 := by
  intro k
  refine ⟨3 * k, by omega, ?_⟩
  have hper : collatzStep^[3] 1 = 1 := by
    show collatzStep (collatzStep (collatzStep 1)) = 1
    rw [collatzStep_one, collatzStep_four, collatzStep_two]
  have hpt : IsPeriodicPt collatzStep 3 1 := hper
  rw [(hpt.mul_const k).eq]
  exact hM

theorem cycleFree_one : CycleFree 1 := fun _ => ⟨0, rfl⟩

theorem not_cycleTrapped_one : ¬ CycleTrapped 1 := fun h => h.2 ⟨0, rfl⟩

/-! ## Section 2: Exact dynamical characterizations -/

/-- Every unbounded Collatz orbit is injective, hence tends to `+∞`. -/
theorem hasUnboundedOrbit_iff_tendsto_atTop (n : ℕ) :
    HasUnboundedOrbit n ↔ Tendsto (fun m => collatzStep^[m] n) atTop atTop := by
  constructor
  · intro hu
    rw [tendsto_atTop_atTop]
    intro B
    by_cases hhit : ∃ i, collatzStep^[i] n ≤ B
    · obtain ⟨i, hi⟩ := hhit
      have hu' : HasUnboundedOrbit (collatzStep^[i] n) := hasUnboundedOrbit_iterate hu i
      obtain ⟨j, _, hlast⟩ := exists_last_visit_of_unbounded hi hu'
      refine ⟨i + j + 1, fun m hm => ?_⟩
      have hsub : m = (m - i) + i := by omega
      rw [hsub, iterate_add_apply]
      exact (hlast (m - i) (by omega)).le
    · push Not at hhit
      exact ⟨0, fun m _ => (hhit m).le⟩
  · intro ht B
    obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.mp ht) (B + 1)
    exact ⟨m, Nat.lt_of_succ_le (hm m le_rfl)⟩

/-- Visiting `[1, M]` at least `M + 1` distinct times forces a repeat, hence boundedness. -/
theorem hasBoundedOrbit_of_visitsLeCount {M n : ℕ} (hn : 0 < n)
    (hv : VisitsLeCount M (M + 1) n) : HasBoundedOrbit n := by
  obtain ⟨S, hcard, hle⟩ := hv
  have hmaps : Set.MapsTo (fun m => collatzStep^[m] n) (S : Set ℕ) (Icc 1 M : Set ℕ) := by
    intro m hm
    exact mem_coe.mpr (mem_Icc.mpr ⟨iterate_collatzStep_pos hn m, hle m (mem_coe.mp hm)⟩)
  have hlt : (Icc 1 M).card < S.card := by
    rw [Nat.card_Icc, hcard]
    omega
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (fun m hm => mem_Icc.mpr ⟨iterate_collatzStep_pos hn m, hle m hm⟩)
  rcases lt_or_gt_of_ne hij with hltij | hgtij
  · exact orbit_bounded_of_repeat hltij heq
  · exact orbit_bounded_of_repeat hgtij heq.symm

/-- `LimInfLe M n` implies visiting `[1, M]` arbitrarily many times, hence boundedness. -/
theorem visitsLeCount_of_limInfLe {M n : ℕ} (h : LimInfLe M n) (K : ℕ) :
    VisitsLeCount M K n := by
  induction K with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ K ih =>
    obtain ⟨S, hcard, hle⟩ := ih
    let bound := if hne : S.Nonempty then S.max' hne + 1 else 0
    obtain ⟨m, hm, hmle⟩ := h bound
    have hnotmem : m ∉ S := by
      intro hmem
      have hne : S.Nonempty := ⟨m, hmem⟩
      have hmax : m ≤ S.max' hne := Finset.le_max' S m hmem
      have hb : bound = S.max' hne + 1 := dite_eq_left hne
      omega
    refine ⟨insert m S, by rw [Finset.card_insert_of_notMem hnotmem, hcard], ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxS
    · exact hmle
    · exact hle x hxS

theorem hasBoundedOrbit_of_limInfLe {M n : ℕ} (hn : 0 < n) (h : LimInfLe M n) :
    HasBoundedOrbit n :=
  hasBoundedOrbit_of_visitsLeCount hn (visitsLeCount_of_limInfLe h (M + 1))

/-- `LimInfLe M n` holds iff `n` enters a positive cycle containing a point `≤ M`. -/
theorem limInfLe_iff_reaches_cycle_le {M n : ℕ} (hn : 0 < n) :
    LimInfLe M n ↔
      ∃ x, 0 < x ∧ x ≤ M ∧ (∃ p, 0 < p ∧ collatzStep^[p] x = x) ∧ reachesTarget x n := by
  constructor
  · intro h
    have hb : HasBoundedOrbit n := hasBoundedOrbit_of_limInfLe hn h
    obtain ⟨i, p, hp, hper⟩ := exists_periodic_of_bounded hb.choose_spec
    obtain ⟨m, hm, hmle⟩ := h i
    refine ⟨collatzStep^[m] n, iterate_collatzStep_pos hn m, hmle, ⟨p, hp, ?_⟩, ⟨m, rfl⟩⟩
    have hsub : m = (m - i) + i := by omega
    rw [hsub, iterate_add_apply, ← iterate_add_apply, Nat.add_comm p (m - i),
      iterate_add_apply, hper]
  · rintro ⟨x, _, hxM, ⟨p, hp, hper⟩, ⟨i, hi⟩⟩ k
    have hpt : IsPeriodicPt collatzStep p x := hper
    refine ⟨p * k + i, by nlinarith, ?_⟩
    rw [iterate_add_apply, hi, (hpt.mul_const k).eq]
    exact hxM

theorem hasBoundedOrbit_iff_exists_limInfLe {n : ℕ} (hn : 0 < n) :
    HasBoundedOrbit n ↔ ∃ M, 1 ≤ M ∧ LimInfLe M n := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨max B 1, le_max_right _ _, fun k => ⟨k, le_rfl, (hB k).trans (le_max_left _ _)⟩⟩
  · rintro ⟨M, _, hM⟩
    exact hasBoundedOrbit_of_limInfLe hn hM

theorem limInfLe_one_iff_reachesOne {n : ℕ} (hn : 0 < n) :
    LimInfLe 1 n ↔ ReachesOne n := by
  constructor
  · intro h
    obtain ⟨m, _, hm⟩ := h 0
    have hpos := iterate_collatzStep_pos hn m
    exact ⟨m, by omega⟩
  · rintro ⟨i, hi⟩ k
    have h1 := limInfLe_one_of_pos (le_refl 1) k
    obtain ⟨m, hm, hmle⟩ := h1
    exact ⟨m + i, by omega, by rwa [iterate_add_apply, hi]⟩

theorem limInfLe_four_iff_reachesOne {n : ℕ} (hn : 0 < n) :
    LimInfLe 4 n ↔ ReachesOne n := by
  constructor
  · intro h
    obtain ⟨m, _, hm⟩ := h 0
    have hpos := iterate_collatzStep_pos hn m
    have hcase : collatzStep^[m] n = 1 ∨ collatzStep^[m] n = 2 ∨
        collatzStep^[m] n = 3 ∨ collatzStep^[m] n = 4 := by omega
    rcases hcase with h1 | h2 | h3 | h4
    · exact ⟨m, h1⟩
    · exact ⟨m + 1, by rw [iterate_succ_apply', h2, collatzStep_two]⟩
    · refine ⟨m + 7, ?_⟩
      rw [show m + 7 = 7 + m by omega, iterate_add_apply, h3]
      decide
    · exact ⟨m + 2, by
        rw [show m + 2 = 2 + m by omega, iterate_add_apply, h4]
        decide⟩
  · intro hr
    have h1 := (limInfLe_one_iff_reachesOne hn).mpr hr
    intro k
    obtain ⟨m, hm, hle⟩ := h1 k
    exact ⟨m, hm, by omega⟩

theorem noNontrivialCycle_iff_forall_cycleFree :
    NoNontrivialCycle ↔ ∀ n, 0 < n → CycleFree n := by
  constructor
  · intro hc n hn hb
    obtain ⟨i, p, hp, hper⟩ := exists_periodic_of_bounded hb.choose_spec
    have hx := iterate_collatzStep_pos hn i
    rcases hc _ p hx hp hper with h1 | h2 | h4
    · exact ⟨i, h1⟩
    · exact ⟨i + 1, by rw [iterate_succ_apply', h2, collatzStep_two]⟩
    · exact ⟨i + 2, by rw [show i + 2 = 2 + i by omega, iterate_add_apply, h4]; decide⟩
  · intro h x p hx hp hper
    have hpt : IsPeriodicPt collatzStep p x := hper
    have hb : HasBoundedOrbit x := by
      refine ⟨∑ k ∈ Finset.range p, collatzStep^[k] x, fun m => ?_⟩
      rw [← hpt.iterate_mod_apply]
      exact Finset.single_le_sum (f := fun k => collatzStep^[k] x) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.mod_lt _ hp))
    obtain ⟨m, hm⟩ := h x hx hb
    have hpm : collatzStep^[p * m] x = x := (hpt.mul_const m).eq
    have hle : m ≤ p * m := Nat.le_mul_of_pos_left m hp
    have : collatzStep^[p * m] x = collatzStep^[p * m - m] 1 := by
      rw [← hm, ← iterate_add_apply, Nat.sub_add_cancel hle]
    rw [hpm] at this
    rw [this]
    exact iterate_one_mem _

theorem noNontrivialCycle_iff_forall_not_cycleTrapped :
    NoNontrivialCycle ↔ ∀ n, 0 < n → ¬ CycleTrapped n := by
  rw [noNontrivialCycle_iff_forall_cycleFree]
  simp only [cycleFree_iff_not_cycleTrapped]

/-! ## Section 3: Exact Tao-to-`NoDivergentOrbit` bridge (unconditional via landed Mazur) -/

/-- Harmonic (logarithmic) sum of the indicator of a predicate `P`. -/
noncomputable def harmonicIndicatorSum (P : ℕ → Prop) (N : ℕ) : ℝ := by
  classical
  exact harmonicSum (fun n => if P n then 1 else 0) N

theorem harmonicIndicatorSum_add_le_one {P Q : ℕ → Prop}
    (hdisj : ∀ n, 0 < n → ¬ (P n ∧ Q n)) (N : ℕ) :
    harmonicIndicatorSum P N + harmonicIndicatorSum Q N ≤ harmonicSum (fun _ => 1) N := by
  classical
  unfold harmonicIndicatorSum harmonicSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n hn
  have hnpos : 0 < n := by have := (mem_Icc.mp hn).1; omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ hnr.le
  by_cases hp : P n
  · have hq : ¬ Q n := fun hq => hdisj n hnpos ⟨hp, hq⟩
    simp [hp, hq]
  · by_cases hq : Q n <;> simp [hp, hq]

theorem harmonicIndicatorSum_unbounded_eq (N : ℕ) :
    harmonicIndicatorSum HasUnboundedOrbit N = harmonicSum unboundedOrbitMark N := by
  classical
  rfl

/-- **Tao-to-`NoDivergentOrbit` (finite multi-visit harmonic form).**
Upgrading Tao's "1 visit to `[1, M]`" to "`M + 1` visits to `[1, M]`" with the exact same
quantifier order `∀ ε > 0, ∃ M` (even on upper logarithmic density) implies `NoDivergentOrbit`. -/
theorem noDivergentOrbit_of_tao_visitsLeCount_harmonic
    (h : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (1 - ε) * harmonicSum (fun _ => 1) N ≤
        harmonicIndicatorSum (VisitsLeCount M (M + 1)) N) :
    NoDivergentOrbit := by
  intro n hn
  change HasBoundedOrbit n
  by_contra hnb
  have hu := (hasUnboundedOrbit_iff_not_hasBoundedOrbit n).mpr hnb
  obtain ⟨ε, hε, hev⟩ :=
    eventual_harmonic_unbounded_lower positiveUnitPredecessorMass_fromMazur hn hu
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  obtain ⟨M, hM⟩ := h (ε / 2) (by positivity)
  obtain ⟨N, hN, hhigh⟩ := hM (max N₀ 1)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hHpos : 0 < harmonicSum (fun _ => 1) N := by
    unfold harmonicSum
    have h1 : (1 : ℕ) ∈ Icc 1 N := mem_Icc.mpr ⟨le_rfl, hN1⟩
    have hle := Finset.single_le_sum
      (f := fun k : ℕ => (1 : ℝ) / (k : ℝ))
      (fun k _ => by positivity) h1
    linarith [show (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 by norm_num]
  have hlow := hN₀ N ((le_max_left _ _).trans hN)
  rw [← harmonicIndicatorSum_unbounded_eq] at hlow
  have hdisj : ∀ k, 0 < k → ¬ (VisitsLeCount M (M + 1) k ∧ HasUnboundedOrbit k) := by
    intro k hk ⟨hv, huk⟩
    exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit k).mp huk
      (hasBoundedOrbit_of_visitsLeCount hk hv)
  have hsum := harmonicIndicatorSum_add_le_one hdisj N
  nlinarith

/-- **Tao-to-`NoDivergentOrbit` (`LimInfLe` harmonic form).** -/
theorem noDivergentOrbit_of_tao_liminf_harmonic
    (h : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (1 - ε) * harmonicSum (fun _ => 1) N ≤ harmonicIndicatorSum (LimInfLe M) N) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_tao_visitsLeCount_harmonic
  intro ε hε
  obtain ⟨M, hM⟩ := h ε hε
  refine ⟨M, fun N₀ => ?_⟩
  obtain ⟨N, hN, hhigh⟩ := hM N₀
  refine ⟨N, hN, hhigh.trans ?_⟩
  classical
  unfold harmonicIndicatorSum harmonicSum
  apply Finset.sum_le_sum
  intro k _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
  dsimp only
  by_cases hl : LimInfLe M k
  · simp [hl, visitsLeCount_of_limInfLe hl (M + 1)]
  · split_ifs <;> norm_num

/-- **Tao-to-`NoDivergentOrbit` (finite multi-visit natural-density form).** -/
theorem noDivergentOrbit_of_tao_visitsLeCount_natural
    (h : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N₀ : ℕ, ∃ N ≥ N₀, 0 < N ∧
      1 - ε ≤ positiveStartsFraction (VisitsLeCount M (M + 1)) N) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_arbitrarily_dense_boundedOrbits positiveUnitPredecessorMass_fromMazur
  intro ε hε N₀
  obtain ⟨M, hM⟩ := h ε hε
  obtain ⟨N, hN, hNpos, hhigh⟩ := hM N₀
  refine ⟨N, hN, hNpos, hhigh.trans ?_⟩
  classical
  unfold boundedOrbitFraction positiveStartsFraction
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact_mod_cast Finset.card_le_card (by
    intro j hj
    rw [mem_filter] at hj ⊢
    exact ⟨hj.1, hasBoundedOrbit_of_visitsLeCount (by omega) hj.2⟩)

/-- **Tao-to-`NoDivergentOrbit` (`LimInfLe` natural-density form).** -/
theorem noDivergentOrbit_of_tao_liminf_natural
    (h : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N₀ : ℕ, ∃ N ≥ N₀, 0 < N ∧
      1 - ε ≤ positiveStartsFraction (LimInfLe M) N) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_tao_visitsLeCount_natural
  intro ε hε
  obtain ⟨M, hM⟩ := h ε hε
  refine ⟨M, fun N₀ => ?_⟩
  obtain ⟨N, hN, hNpos, hhigh⟩ := hM N₀
  exact ⟨N, hN, hNpos, hhigh.trans
    (positiveStartsFraction_mono (fun n hn => visitsLeCount_of_limInfLe hn (M + 1)) N)⟩

/-- Quantitative ceiling on the least unbounded orbit from a single-visit harmonic bound. -/
theorem exists_unbounded_le_of_harmonic_visits {ε : ℝ} {M N : ℕ}
    (hlow : ε * harmonicSum (fun _ => 1) N ≤ harmonicIndicatorSum HasUnboundedOrbit N)
    (hhigh : (1 - ε) * harmonicSum (fun _ => 1) N < harmonicIndicatorSum (VisitsLe M) N) :
    ∃ x, 0 < x ∧ x ≤ M ∧ HasUnboundedOrbit x := by
  by_contra hnone
  push Not at hnone
  have hdisj : ∀ n, 0 < n → ¬ (VisitsLe M n ∧ HasUnboundedOrbit n) := by
    intro n hn ⟨⟨m, hm⟩, hunb⟩
    have hxm : 0 < collatzStep^[m] n := iterate_collatzStep_pos hn m
    exact hnone (collatzStep^[m] n) hxm hm (hasUnboundedOrbit_iterate hunb m)
  have hsum := harmonicIndicatorSum_add_le_one hdisj N
  linarith

/-! ## Section 4: Decoupled density laws for `NoNontrivialCycle` (unconditional via Mazur) -/

noncomputable def cycleTrappedFraction (N : ℕ) : ℝ :=
  positiveStartsFraction CycleTrapped N

noncomputable def cycleFreeFraction (N : ℕ) : ℝ :=
  positiveStartsFraction CycleFree N

theorem cycleFreeFraction_add_cycleTrappedFraction {N : ℕ} (hN : 0 < N) :
    cycleFreeFraction N + cycleTrappedFraction N = 1 := by
  classical
  have hcard :
      ((Finset.range N).filter fun j => CycleFree (j + 1)).card +
        ((Finset.range N).filter fun j => ¬ CycleFree (j + 1)).card = N := by
    simpa only [Finset.card_range] using
      (Finset.card_filter_add_card_filter_not (s := Finset.range N)
        (fun j => CycleFree (j + 1)))
  simp only [cycleFreeFraction, cycleTrappedFraction, positiveStartsFraction,
    cycleFree_iff_not_cycleTrapped, not_not] at hcard ⊢
  rw [← add_div, ← Nat.cast_add, hcard, div_self (by exact_mod_cast hN.ne')]

theorem cycleTrapped_of_reachesTarget {a n : ℕ} (ha : CycleTrapped a)
    (hr : reachesTarget a n) : CycleTrapped n := by
  obtain ⟨i, hi⟩ := hr
  have hinv : ∀ k x, CycleTrapped x ↔ CycleTrapped (collatzStep^[k] x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [iterate_succ_apply]
      exact (cycleTrapped_collatzStep x).trans (ih (collatzStep x))
  exact (hinv i n).mpr (by rwa [hi])

theorem predecessorFraction_le_cycleTrappedFraction {a : ℕ} (ha : CycleTrapped a) (N : ℕ) :
    predecessorFraction a N ≤ cycleTrappedFraction N :=
  positiveStartsFraction_mono (fun _ hr => cycleTrapped_of_reachesTarget ha hr) N

/-- One nontrivial cycle forces positive lower natural density of `CycleTrapped` starts. -/
theorem cycleTrappedFraction_eventually_lower_bound {n : ℕ} (hn : 0 < n) (ht : CycleTrapped n) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, δ ≤ cycleTrappedFraction N := by
  obtain ⟨δ, hδ, J, N₀, hmass⟩ :=
    late_predecessorFraction_uniform_lower_bound positiveUnitPredecessorMass_fromMazur hn
  have hinv : ∀ k x, CycleTrapped x ↔ CycleTrapped (collatzStep^[k] x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [iterate_succ_apply]
      exact (cycleTrapped_collatzStep x).trans (ih (collatzStep x))
  refine ⟨δ, hδ, N₀, fun N hN => ?_⟩
  exact (hmass J le_rfl N hN).trans
    (predecessorFraction_le_cycleTrappedFraction ((hinv J n).mp ht) N)

/-- One nontrivial cycle forces positive eventual logarithmic density of `CycleTrapped` starts. -/
theorem eventual_harmonic_cycleTrapped_lower {n : ℕ} (hn : 0 < n) (ht : CycleTrapped n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N in atTop,
      ε * harmonicSum (fun _ => 1) N ≤ harmonicIndicatorSum CycleTrapped N := by
  classical
  obtain ⟨δ, hδ, N₀, hN₀⟩ := cycleTrappedFraction_eventually_lower_bound hn ht
  have havg : ∀ N, cycleTrappedFraction N =
      (∑ k ∈ Icc 1 N, (if CycleTrapped k then (1 : ℝ) else 0)) / (N : ℝ) := by
    intro N
    have hsum : (∑ i ∈ range N, (if CycleTrapped (i + 1) then (1 : ℝ) else 0)) =
        ∑ k ∈ Icc 1 N, (if CycleTrapped k then (1 : ℝ) else 0) := by
      apply Finset.sum_bij (fun i _ => i + 1)
      · intro i hi; exact mem_Icc.mpr (by have := mem_range.mp hi; omega)
      · intro i _ j _ hij; omega
      · intro k hk; exact ⟨k - 1, mem_range.mpr (by have := mem_Icc.mp hk; omega), by
          have := mem_Icc.mp hk; omega⟩
      · intro _ _; rfl
    rw [← hsum]
    simp [cycleTrappedFraction, positiveStartsFraction]
  have hmean : ∀ᶠ N in atTop,
      δ ≤ (∑ k ∈ Icc 1 N, (if CycleTrapped k then (1 : ℝ) else 0)) / (N : ℝ) := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    rw [← havg]
    exact hN₀ N hN
  obtain ⟨C, hC⟩ := eventual_harmonicSum_lower_of_cesaro_lower hmean
  have hlarge := tendsto_harmonicSum_one_atTop.eventually_ge_atTop (C / (δ / 2))
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [hC, hlarge] with N hN hHN
  have hle := (div_le_iff₀ (show 0 < δ / 2 by positivity)).1 hHN
  unfold harmonicIndicatorSum
  linarith only [hN, hle]

/-- Upper natural density one of `CycleFree` starts is equivalent to `NoNontrivialCycle`. -/
def ArbitrarilyDenseCycleFree : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N : ℕ,
    N₀ ≤ N ∧ 0 < N ∧ 1 - ε ≤ cycleFreeFraction N

theorem noNontrivialCycle_iff_arbitrarily_dense_cycleFree :
    NoNontrivialCycle ↔ ArbitrarilyDenseCycleFree := by
  constructor
  · intro hc ε hε N₀
    have hall : ∀ n, 0 < n → CycleFree n := noNontrivialCycle_iff_forall_cycleFree.mp hc
    let N := max N₀ 1
    have hN : 0 < N := by dsimp [N]; omega
    refine ⟨N, le_max_left _ _, hN, ?_⟩
    have h1 : cycleFreeFraction N = 1 := by
      classical
      have hf : ∀ j : ℕ, CycleFree (j + 1) := fun j => hall (j + 1) (by omega)
      simp [cycleFreeFraction, positiveStartsFraction, hf, hN.ne']
    linarith
  · intro hdense
    rw [noNontrivialCycle_iff_forall_not_cycleTrapped]
    intro n hn ht
    obtain ⟨δ, hδ, N₀, hmass⟩ := cycleTrappedFraction_eventually_lower_bound hn ht
    obtain ⟨N, hN, hNpos, hhigh⟩ := hdense (δ / 2) (by positivity) N₀
    linarith [hmass N hN, cycleFreeFraction_add_cycleTrappedFraction hNpos]

/-- Cofinal vanishing of the logarithmic density of `CycleTrapped` implies `NoNontrivialCycle`. -/
theorem noNontrivialCycle_of_arbitrarily_small_harmonic_cycleTrapped
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      harmonicIndicatorSum CycleTrapped N < ε * harmonicSum (fun _ => 1) N) :
    NoNontrivialCycle := by
  rw [noNontrivialCycle_iff_forall_not_cycleTrapped]
  intro n hn ht
  obtain ⟨ε, hε, he⟩ := eventual_harmonic_cycleTrapped_lower hn ht
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp he
  obtain ⟨N, hN, hlt⟩ := hsmall ε hε N₀
  exact (not_lt_of_ge (hN₀ N hN)) hlt

#print axioms hasUnboundedOrbit_iff_tendsto_atTop
#print axioms hasBoundedOrbit_of_visitsLeCount
#print axioms limInfLe_iff_reaches_cycle_le
#print axioms hasBoundedOrbit_iff_exists_limInfLe
#print axioms limInfLe_one_iff_reachesOne
#print axioms limInfLe_four_iff_reachesOne
#print axioms noDivergentOrbit_of_tao_visitsLeCount_harmonic
#print axioms noDivergentOrbit_of_tao_liminf_harmonic
#print axioms noDivergentOrbit_of_tao_visitsLeCount_natural
#print axioms noDivergentOrbit_of_tao_liminf_natural
#print axioms exists_unbounded_le_of_harmonic_visits
#print axioms cycleTrappedFraction_eventually_lower_bound
#print axioms eventual_harmonic_cycleTrapped_lower
#print axioms noNontrivialCycle_iff_arbitrarily_dense_cycleFree
#print axioms noNontrivialCycle_of_arbitrarily_small_harmonic_cycleTrapped

end CollatzConjecture.DivergenceTailFiltration
