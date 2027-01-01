import Collatz.Community.Ledger.DivergenceTailFiltration
import Collatz.Community.Ledger.TowerJumpLevelFour

/-!
# Decoupled one-way level-4 tower-jump reductions for `NoDivergentOrbit` and `NoNontrivialCycle`

Breaks out of universal boolean `P`-constancy on `TowerJumpLevelFour`, which only requires a
**one-way** binary implication `P (16*u - 1) → P (32*u - 1)` rather than a two-way equivalence
or orbit meeting:

1. **Decoupled `NoDivergentOrbit` (`noDivergentOrbit_iff_binary_bounded`,
   `noDivergentOrbit_iff_binary_unbounded_shorten`, `noDivergentOrbit_iff_binary_tendsto_shorten`,
   `noDivergentOrbit_iff_levelFour_bounded`):**
   `NoDivergentOrbit` is equivalent to `∀ u > 0, HasBoundedOrbit (16*u - 1) → HasBoundedOrbit (32*u - 1)`,
   and equivalently to **1-bit tail shortening preserving divergence**:
   `∀ u > 0, HasUnboundedOrbit (32*u - 1) → HasUnboundedOrbit (16*u - 1)`.
2. **Non-uniform quantitative cycle-tolerant couplings (`noDivergentOrbit_of_binary_limInf_coupling`,
   `noDivergentOrbit_of_binary_visitsLeCount_coupling`):**
   For *any* growth function `Φ : ℕ → ℕ → ℕ`, if `LimInfLe M (16*u - 1)` implies
   `LimInfLe (Φ u M) (32*u - 1)` (or even the purely finite-time event
   `VisitsLeCount (Φ u M) (Φ u M + 1) (32*u - 1)`), then `NoDivergentOrbit` holds—without
   requiring `16*u - 1` and `32*u - 1` to meet or share a cycle.
3. **Uniform threshold `M` (`noDivergentOrbit_and_cycleMin_le_of_binary_limInf`,
   `collatz_of_binary_limInf_and_verified_range`):**
   For any fixed `M ≥ 1`, `Binary (LimInfLe M)` simultaneously proves `NoDivergentOrbit` and
   bounds every positive cycle's minimum by `M`; combining it with finite verification up to `M`
   proves full Collatz.
4. **Decoupled `NoNontrivialCycle` (`noNontrivialCycle_iff_binary_cycleFree`,
   `noNontrivialCycle_iff_binary_cycleTrapped_shorten`, `noNontrivialCycle_iff_levelFour_cycleFree`):**
   Exact one-way level-4 binary and crest-jump equivalents for `NoNontrivialCycle`.
-/

namespace CollatzConjecture.TowerJumpDecoupled

open Filter Function
open DivergenceTailFiltration
open TowerJumpLevelFourCore (Binary)
open TowerJumpLevelFour (label_of_binary)

/-! ## Section 1: Decoupled `NoDivergentOrbit` via level-4 one-way binary jumps -/

/-- **`NoDivergentOrbit` is equivalent to the one-way level-4 binary boundedness jump.** -/
theorem noDivergentOrbit_iff_binary_bounded :
    NoDivergentOrbit ↔ Binary HasBoundedOrbit := by
  constructor
  · intro hd u hu _
    exact hd (32 * u - 1) (by omega)
  · intro hb n hn
    exact label_of_binary hasBoundedOrbit_shortcutStep hb hasBoundedOrbit_one n hn

/-- **Contrapositive form:** `NoDivergentOrbit` holds iff 1-bit tail shortening
`32*u - 1 ↦ 16*u - 1` preserves divergence. -/
theorem noDivergentOrbit_iff_binary_unbounded_shorten :
    NoDivergentOrbit ↔
      ∀ u : ℕ, 0 < u → HasUnboundedOrbit (32 * u - 1) → HasUnboundedOrbit (16 * u - 1) := by
  rw [noDivergentOrbit_iff_binary_bounded]
  unfold Binary
  constructor
  · intro hb u hu hu32
    rw [hasUnboundedOrbit_iff_not_hasBoundedOrbit] at hu32 ⊢
    exact fun h16 => hu32 (hb u hu h16)
  · intro hshort u hu h16
    by_contra hnb32
    have hu32 := (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr hnb32
    exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp (hshort u hu hu32) h16

/-- **`Tendsto` form:** `NoDivergentOrbit` holds iff tending to `+∞` is preserved by
`32*u - 1 ↦ 16*u - 1`. -/
theorem noDivergentOrbit_iff_binary_tendsto_shorten :
    NoDivergentOrbit ↔
      ∀ u : ℕ, 0 < u →
        Tendsto (fun m => collatzStep^[m] (32 * u - 1)) atTop atTop →
        Tendsto (fun m => collatzStep^[m] (16 * u - 1)) atTop atTop := by
  rw [noDivergentOrbit_iff_binary_unbounded_shorten]
  constructor
  · intro h u hu ht
    exact (hasUnboundedOrbit_iff_tendsto_atTop _).mp
      (h u hu ((hasUnboundedOrbit_iff_tendsto_atTop _).mpr ht))
  · intro h u hu hu32
    exact (hasUnboundedOrbit_iff_tendsto_atTop _).mpr
      (h u hu ((hasUnboundedOrbit_iff_tendsto_atTop _).mp hu32))

/-- **Crest-jump form (`LevelAt 4`):** `NoDivergentOrbit` is equivalent to the level-4
forward tower jump `HasBoundedOrbit (c - 1) → HasBoundedOrbit (3*c - 1)` for `81 ∣ c`, `c % 4 = 1`. -/
theorem noDivergentOrbit_iff_levelFour_bounded :
    NoDivergentOrbit ↔ DeepTowerJumpTwo.LevelAt 4 HasBoundedOrbit := by
  rw [DeepTowerJumpTwo.levelAt_iff_binary_compression hasBoundedOrbit_shortcutStep 4 (by decide)]
  exact noDivergentOrbit_iff_binary_bounded

/-! ## Section 2: Non-uniform quantitative & finite-visit cycle-tolerant couplings -/

/-- **Non-uniform quantitative tail-minimum coupling:** for *any* growth function
`Φ : ℕ → ℕ → ℕ`, if `LimInfLe M (16*u - 1)` implies `LimInfLe (Φ u M) (32*u - 1)`, then
`NoDivergentOrbit` holds. Neither orbit meetings nor shared cycles are required. -/
theorem noDivergentOrbit_of_binary_limInf_coupling (Φ : ℕ → ℕ → ℕ)
    (h : ∀ u M : ℕ, 0 < u → 1 ≤ M →
      LimInfLe M (16 * u - 1) → LimInfLe (Φ u M) (32 * u - 1)) :
    NoDivergentOrbit := by
  rw [noDivergentOrbit_iff_binary_bounded]
  intro u hu hb16
  obtain ⟨M, hM1, hlim16⟩ := (hasBoundedOrbit_iff_exists_limInfLe (by omega)).mp hb16
  exact hasBoundedOrbit_of_limInfLe (by omega) (h u M hu hM1 hlim16)

/-- **Purely finite-time multi-visit coupling:** for *any* `Φ : ℕ → ℕ → ℕ`, if
`LimInfLe M (16*u - 1)` forces `32*u - 1` to visit `[1, Φ u M]` at least `Φ u M + 1` times,
then `NoDivergentOrbit` holds. -/
theorem noDivergentOrbit_of_binary_visitsLeCount_coupling (Φ : ℕ → ℕ → ℕ)
    (h : ∀ u M : ℕ, 0 < u → 1 ≤ M →
      LimInfLe M (16 * u - 1) → VisitsLeCount (Φ u M) (Φ u M + 1) (32 * u - 1)) :
    NoDivergentOrbit := by
  rw [noDivergentOrbit_iff_binary_bounded]
  intro u hu hb16
  obtain ⟨M, hM1, hlim16⟩ := (hasBoundedOrbit_iff_exists_limInfLe (by omega)).mp hb16
  exact hasBoundedOrbit_of_visitsLeCount (by omega) (h u M hu hM1 hlim16)

/-! ## Section 3: Uniform threshold `M` (simultaneous divergence + cycle-minimum bound) -/

/-- For any fixed `M ≥ 1`, `Binary (LimInfLe M)` makes every positive orbit satisfy `LimInfLe M`. -/
theorem limInfLe_all_of_binary {M : ℕ} (hM : 1 ≤ M) (hb : Binary (LimInfLe M)) :
    ∀ n : ℕ, 0 < n → LimInfLe M n :=
  label_of_binary (limInfLe_shortcutStep M) hb (limInfLe_one_of_pos hM)

/-- For any fixed `M ≥ 1`, `Binary (LimInfLe M)` proves *both* `NoDivergentOrbit` and that
every positive periodic orbit visits `[1, M]`. -/
theorem noDivergentOrbit_and_cycleMin_le_of_binary_limInf {M : ℕ} (hM : 1 ≤ M)
    (hb : Binary (LimInfLe M)) :
    NoDivergentOrbit ∧
      (∀ x p : ℕ, 0 < x → 0 < p → collatzStep^[p] x = x →
        ∃ k : ℕ, collatzStep^[k] x ≤ M) := by
  have hall := limInfLe_all_of_binary hM hb
  refine ⟨fun n hn => hasBoundedOrbit_of_limInfLe hn (hall n hn), ?_⟩
  intro x p hx _ _
  obtain ⟨k, _, hle⟩ := hall x hx 0
  exact ⟨k, hle⟩

/-- Combining `Binary (LimInfLe M)` with a finite check that all `1 ≤ x ≤ M` reach `1`
yields both open steps of the Collatz conjecture. -/
theorem collatz_of_binary_limInf_and_verified_range {M : ℕ} (hM : 1 ≤ M)
    (hverif : ∀ x : ℕ, 0 < x → x ≤ M → ReachesOne x)
    (hb : Binary (LimInfLe M)) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  have hall := limInfLe_all_of_binary hM hb
  apply open_steps_of_collatz
  intro n hn
  obtain ⟨m, _, hmle⟩ := hall n hn 0
  have hxm : 0 < collatzStep^[m] n := iterate_collatzStep_pos hn m
  exact (reachesOne_iff_iterate m n).mp (hverif _ hxm hmle)

/-! ## Section 4: Decoupled `NoNontrivialCycle` via level-4 one-way binary jumps -/

/-- **`NoNontrivialCycle` is equivalent to the one-way level-4 binary `CycleFree` jump.** -/
theorem noNontrivialCycle_iff_binary_cycleFree :
    NoNontrivialCycle ↔ Binary CycleFree := by
  rw [noNontrivialCycle_iff_forall_cycleFree]
  constructor
  · intro hc u hu _
    exact hc (32 * u - 1) (by omega)
  · intro hb n hn
    exact label_of_binary cycleFree_shortcutStep hb cycleFree_one n hn

/-- **Contrapositive form:** `NoNontrivialCycle` holds iff 1-bit tail shortening
`32*u - 1 ↦ 16*u - 1` preserves `CycleTrapped`. -/
theorem noNontrivialCycle_iff_binary_cycleTrapped_shorten :
    NoNontrivialCycle ↔
      ∀ u : ℕ, 0 < u → CycleTrapped (32 * u - 1) → CycleTrapped (16 * u - 1) := by
  rw [noNontrivialCycle_iff_binary_cycleFree]
  unfold Binary
  constructor
  · intro hb u hu ht32
    by_contra hnt16
    have hcf16 := (cycleFree_iff_not_cycleTrapped _).mpr hnt16
    exact (cycleFree_iff_not_cycleTrapped _).mp (hb u hu hcf16) ht32
  · intro hshort u hu hcf16
    rw [cycleFree_iff_not_cycleTrapped] at hcf16 ⊢
    exact fun ht32 => hcf16 (hshort u hu ht32)

/-- **Crest-jump form (`LevelAt 4`):** `NoNontrivialCycle` is equivalent to `LevelAt 4 CycleFree`. -/
theorem noNontrivialCycle_iff_levelFour_cycleFree :
    NoNontrivialCycle ↔ DeepTowerJumpTwo.LevelAt 4 CycleFree := by
  rw [DeepTowerJumpTwo.levelAt_iff_binary_compression cycleFree_shortcutStep 4 (by decide)]
  exact noNontrivialCycle_iff_binary_cycleFree

#print axioms noDivergentOrbit_iff_binary_bounded
#print axioms noDivergentOrbit_iff_binary_unbounded_shorten
#print axioms noDivergentOrbit_iff_binary_tendsto_shorten
#print axioms noDivergentOrbit_iff_levelFour_bounded
#print axioms noDivergentOrbit_of_binary_limInf_coupling
#print axioms noDivergentOrbit_of_binary_visitsLeCount_coupling
#print axioms limInfLe_all_of_binary
#print axioms noDivergentOrbit_and_cycleMin_le_of_binary_limInf
#print axioms collatz_of_binary_limInf_and_verified_range
#print axioms noNontrivialCycle_iff_binary_cycleFree
#print axioms noNontrivialCycle_iff_binary_cycleTrapped_shorten
#print axioms noNontrivialCycle_iff_levelFour_cycleFree

end CollatzConjecture.TowerJumpDecoupled
