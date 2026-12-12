import Collatz.Community.Ledger.DivergenceTailFiltration
import Collatz.Community.Ledger.OneFamilySourceDescentBypass
import Collatz.Community.Ledger.OneFamilyRow166SourceBypass

/-!
# Decoupling `OneFamilySourceDescentBypass` and formal subsumption of `OneFamilyRow166SourceBypass`

1. `support_sub_row166`: proves formally that `OneFamilySourceDescentBypass.Support c` implies
   `OneFamilyRow166SourceBypass.SStarAvoidRow166 c` (every row-166 window source satisfies
   `RawDescent` via `OneFamilyRow166WindowReturn.smaller_unit_and_drops`).
2. `noDivergentOrbit_iff_sourceDescent_bounded`: decouples `OneFamilySourceDescentBypass` to
   `NoDivergentOrbit` alone on the sharpest landed sparse support.
3. `noNontrivialCycle_iff_sourceDescent_cycleFree`: decouples `OneFamilySourceDescentBypass` to
   `NoNontrivialCycle` alone.
4. `noDivergentOrbit_and_cycleMin_le_of_sourceDescent_limInf`: quantitative tail-minimum threshold
   `LimInfLe M` on `OneFamilySourceDescentBypass.Support`.
-/

namespace CollatzConjecture.SourceDescentDecoupled

open DivergenceTailFiltration
open OneFamilyRetainedSource (ForwardPaid)
open OneFamilySourceDescentBypass (RawDescent Support constant_iff_source_descent)
open TriplingOneFamilySparseRequests (Q)

/-- Every row-166 window source satisfies `RawDescent` (at clocks `76` and `1` against a smaller
positive ternary unit, which is automatically `Keep`). -/
theorem rawDescent_of_row166_window (r : ℕ) :
    RawDescent (SparseOwnerReturns.source (195830983421 + 247669456896 * r)) := by
  have h := OneFamilyRow166WindowReturn.smaller_unit_and_drops r
  dsimp only at h
  obtain ⟨wpos, wlt, wmod3, wstep, -, -⟩ := h
  refine ⟨_, 76, 1, wpos, wlt, Or.inr (Or.inl (by omega)), ?_⟩
  simpa only [Function.iterate_one] using wstep.symm

/-- **Formal subsumption:** `OneFamilySourceDescentBypass.Support ⊆ OneFamilyRow166SourceBypass.SStarAvoidRow166`. -/
theorem support_sub_row166 {c : ℕ} (hc : Support c) :
    OneFamilyRow166SourceBypass.SStarAvoidRow166 c := by
  obtain ⟨q, hq, t, hs, he, hr, alive, kept, offset, owner, visitor, double, rows, noDesc⟩ := hc
  refine ⟨q, hq, t, hs, he, hr, alive, kept, offset, owner, visitor, double, rows, ?_⟩
  rintro ⟨r, hsrc⟩
  apply noDesc
  rw [hsrc]
  exact rawDescent_of_row166_window r

/-- **`NoDivergentOrbit` is equivalent to `HasBoundedOrbit` comparisons on `Support \ ForwardPaid`.** -/
theorem noDivergentOrbit_iff_sourceDescent_bounded :
    NoDivergentOrbit ↔
      ∀ c : ℕ, Support c → ¬ ForwardPaid c → Q HasBoundedOrbit c := by
  rw [← constant_iff_source_descent hasBoundedOrbit_shortcutStep]
  constructor
  · intro hd n hn
    exact ⟨fun _ => hasBoundedOrbit_one, fun _ => hd n hn⟩
  · intro h n hn
    exact (h n hn).mpr hasBoundedOrbit_one

/-- **`NoNontrivialCycle` is equivalent to `CycleFree` comparisons on `Support \ ForwardPaid`.** -/
theorem noNontrivialCycle_iff_sourceDescent_cycleFree :
    NoNontrivialCycle ↔
      ∀ c : ℕ, Support c → ¬ ForwardPaid c → Q CycleFree c := by
  rw [noNontrivialCycle_iff_forall_cycleFree,
    ← constant_iff_source_descent cycleFree_shortcutStep]
  constructor
  · intro hc n hn
    exact ⟨fun _ => cycleFree_one, fun _ => hc n hn⟩
  · intro h n hn
    exact (h n hn).mpr cycleFree_one

/-- For any fixed threshold `M ≥ 1`, `LimInfLe M` comparisons on `Support \ ForwardPaid` prove
*both* `NoDivergentOrbit` and that every positive cycle visits `[1, M]`. -/
theorem noDivergentOrbit_and_cycleMin_le_of_sourceDescent_limInf {M : ℕ} (hM : 1 ≤ M)
    (h : ∀ c : ℕ, Support c → ¬ ForwardPaid c → Q (LimInfLe M) c) :
    NoDivergentOrbit ∧
      (∀ x p : ℕ, 0 < x → 0 < p → collatzStep^[p] x = x →
        ∃ k : ℕ, collatzStep^[k] x ≤ M) := by
  have hall : ∀ n : ℕ, 0 < n → LimInfLe M n := fun n hn =>
    ((constant_iff_source_descent (limInfLe_shortcutStep M)).mpr h n hn).mpr
      (limInfLe_one_of_pos hM)
  refine ⟨fun n hn => hasBoundedOrbit_of_limInfLe hn (hall n hn), ?_⟩
  intro x p hx _ _
  obtain ⟨k, _, hle⟩ := hall x hx 0
  exact ⟨k, hle⟩

#print axioms rawDescent_of_row166_window
#print axioms support_sub_row166
#print axioms noDivergentOrbit_iff_sourceDescent_bounded
#print axioms noNontrivialCycle_iff_sourceDescent_cycleFree
#print axioms noDivergentOrbit_and_cycleMin_le_of_sourceDescent_limInf

end CollatzConjecture.SourceDescentDecoupled
