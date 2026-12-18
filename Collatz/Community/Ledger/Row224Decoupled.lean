import Collatz.Community.Ledger.DivergenceTailFiltration
import Collatz.Community.Ledger.Row224TwoAnchorDescent

/-!
# Decoupling the single-progression Row-224 chain (`244 + 576 * t`)

Previously, `Row224TwoAnchorDescent.open_steps_iff_single` coupled both open steps into
`(NoNontrivialCycle ∧ NoDivergentOrbit) ↔ SingleHeightResidual L ReachesOne`.
Because every underlying step (`OneFamilyEvenCoverLow0`, `CollatzSingleHeightReduction`,
`SingleHeightTowerElimination`, `Row224TwoAnchorDescent.single_paid`) is polymorphic in an
arbitrary shortcut-invariant label `P`, we decouple the Row-224 chain completely:

1. `constant_iff_singleHeightResidual`: for any shortcut-invariant `P` and `2^31 < L`,
   `(∀ n > 0, P n ↔ P 1) ↔ SingleHeightResidual L P`.
2. `noDivergentOrbit_iff_row224_bounded`: `NoDivergentOrbit ↔ SingleHeightResidual L HasBoundedOrbit`.
3. `noNontrivialCycle_iff_row224_cycleFree`: `NoNontrivialCycle ↔ SingleHeightResidual L CycleFree`.
4. `noDivergentOrbit_and_cycleMin_le_of_row224_limInf` & `collatz_of_row224_limInf_and_verified_range`:
   quantitative tail-minimum threshold `LimInfLe M` on the single Row-224 progression.
-/

namespace CollatzConjecture.Row224Decoupled

open DivergenceTailFiltration
open CollatzSingleHeightReduction (weight)
open SingleHeightTowerElimination (InAnchorTower residue_agreement_iff_off_towers)
open Row224TwoAnchorDescent (Cut single_paid)
open ThreeLowPairRank (Q)

/-- Remaining single-progression obligation on `244 + 576 * t` for an arbitrary label `P`. -/
def SingleHeightResidual (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ t : ℕ, ¬ InAnchorTower L t → ¬ Cut (244 + 576 * t) →
    TriplingAgreementBelowWith (weight L) P (244 + 576 * t) → Q P (244 + 576 * t)

/-- **General per-label constancy on Row 224:** for any shortcut-invariant `P` and `2^31 < L`,
`P` is constant on all positive integers iff `SingleHeightResidual L P` holds. -/
theorem constant_iff_singleHeightResidual {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (big : 2 ^ 31 < L) :
    (∀ n : ℕ, 0 < n → (P n ↔ P 1)) ↔ SingleHeightResidual L P := by
  constructor
  · intro all t _ _ _
    exact (all (244 + 576 * t) (by omega)).trans
      (all (9 * (244 + 576 * t) - 1) (by omega)).symm
  · intro hres n hn
    have hoff : SingleHeightTowerElimination.SingleHeightOffTowers L P := by
      intro t off below
      by_cases hcut : Cut (244 + 576 * t)
      · exact single_paid inv hcut below
      · exact hres t off hcut below
    have hall : ∀ m : ℕ, 0 < m → m % 9 = 1 → Q P m :=
      (residue_agreement_iff_off_towers inv big).mpr hoff
    exact EvenCoverCert.invariant_of_low0 inv
      (fun k => hall (10 + 288 * k) (by omega) (by omega)) n hn

/-- **`NoDivergentOrbit` is equivalent to `SingleHeightResidual L HasBoundedOrbit`.** -/
theorem noDivergentOrbit_iff_row224_bounded {L : ℕ} (big : 2 ^ 31 < L) :
    NoDivergentOrbit ↔ SingleHeightResidual L HasBoundedOrbit := by
  rw [← constant_iff_singleHeightResidual hasBoundedOrbit_shortcutStep big]
  constructor
  · intro hd n hn
    exact ⟨fun _ => hasBoundedOrbit_one, fun _ => hd n hn⟩
  · intro h n hn
    exact (h n hn).mpr hasBoundedOrbit_one

/-- **`NoNontrivialCycle` is equivalent to `SingleHeightResidual L CycleFree`.** -/
theorem noNontrivialCycle_iff_row224_cycleFree {L : ℕ} (big : 2 ^ 31 < L) :
    NoNontrivialCycle ↔ SingleHeightResidual L CycleFree := by
  rw [noNontrivialCycle_iff_forall_cycleFree,
    ← constant_iff_singleHeightResidual cycleFree_shortcutStep big]
  constructor
  · intro hc n hn
    exact ⟨fun _ => cycleFree_one, fun _ => hc n hn⟩
  · intro h n hn
    exact (h n hn).mpr cycleFree_one

/-- For any fixed threshold `M ≥ 1`, `SingleHeightResidual L (LimInfLe M)` proves *both*
`NoDivergentOrbit` and that every positive cycle visits `[1, M]`. -/
theorem noDivergentOrbit_and_cycleMin_le_of_row224_limInf {L M : ℕ}
    (big : 2 ^ 31 < L) (hM : 1 ≤ M) (h : SingleHeightResidual L (LimInfLe M)) :
    NoDivergentOrbit ∧
      (∀ x p : ℕ, 0 < x → 0 < p → collatzStep^[p] x = x →
        ∃ k : ℕ, collatzStep^[k] x ≤ M) := by
  have hall : ∀ n : ℕ, 0 < n → LimInfLe M n := fun n hn =>
    ((constant_iff_singleHeightResidual (limInfLe_shortcutStep M) big).mpr h n hn).mpr
      (limInfLe_one_of_pos hM)
  refine ⟨fun n hn => hasBoundedOrbit_of_limInfLe hn (hall n hn), ?_⟩
  intro x p hx _ _
  obtain ⟨k, _, hle⟩ := hall x hx 0
  exact ⟨k, hle⟩

/-- Combining `SingleHeightResidual L (LimInfLe M)` with finite verification up to `M`
gives both open steps of the Collatz conjecture. -/
theorem collatz_of_row224_limInf_and_verified_range {L M : ℕ}
    (big : 2 ^ 31 < L) (hM : 1 ≤ M)
    (hverif : ∀ x : ℕ, 0 < x → x ≤ M → ReachesOne x)
    (h : SingleHeightResidual L (LimInfLe M)) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  have hall : ∀ n : ℕ, 0 < n → LimInfLe M n := fun n hn =>
    ((constant_iff_singleHeightResidual (limInfLe_shortcutStep M) big).mpr h n hn).mpr
      (limInfLe_one_of_pos hM)
  apply open_steps_of_collatz
  intro n hn
  obtain ⟨m, _, hmle⟩ := hall n hn 0
  have hxm : 0 < collatzStep^[m] n := iterate_collatzStep_pos hn m
  exact (reachesOne_iff_iterate m n).mp (hverif _ hxm hmle)

#print axioms constant_iff_singleHeightResidual
#print axioms noDivergentOrbit_iff_row224_bounded
#print axioms noNontrivialCycle_iff_row224_cycleFree
#print axioms noDivergentOrbit_and_cycleMin_le_of_row224_limInf
#print axioms collatz_of_row224_limInf_and_verified_range

end CollatzConjecture.Row224Decoupled
