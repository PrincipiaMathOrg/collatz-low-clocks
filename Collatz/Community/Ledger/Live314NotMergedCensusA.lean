import Collatz.Community.Ledger.MergedEvenScanBase
import Collatz.Community.Ledger.Live314Exclusions

set_option maxHeartbeats 3200000
set_option maxRecDepth 100000

/- Live314-and-not-Merged census below h < 20000, part A1 (classes 0-3).

The census predicate at height `h` is the landed
`Row314SeedContraction.Live314 h ∧ ¬ OriginalPaidRayResidual.Merged
(parent h)` with `parent h = 82 + 288 * h`, the form in which the
predicates occur in `Row314SeedContraction.cut_at_rank`.

Below 20000, `Live314` is the decidable residue test
`h % 32 ≠ 25 ∧ h % 16 ≠ 11`: the remaining existential clause of
`Live314Exclusions.live314_iff_residues` would force
`h % 131072 = 121363` (`Live314Exclusions.exists_clause_residue`),
impossible for `h < 20000`.

`Merged (parent h)` is decided by the bounded lockstep tests of the
landed `MergedEvenScanBase` at fuel 448 (every pair below 20000
reaches the diagonal or the anti-phase pair within 438 steps, checked
independently in exact arithmetic): `mergedTest` is `lockDiag`, and
`antiTest` is `lockAnti`, whose soundness (`lockDiag_spec`,
`lockAnti_spec`, `not_merged_of_anti`) is landed.

This file proves, by kernel `decide`, the entry dichotomy and the
exact counts for height classes `h % 16 = 0, ..., 3` (1250 heights
each), plus the bridge identifying the Bool census test with the
landed Prop predicate on those classes.  A single file with eight
classes timed out on the build server (900 s), so the classwork is
split: classes 4-7 are in `Live314NotMergedCensusA2`, classes 8-15
and the total 7298 are in `Live314NotMergedCensusB`.  Scope: this finite slice
only; both row-314 callbacks and ChartAsk remain open. -/
namespace CollatzConjecture.Live314NotMergedCensus

open CollatzConjecture.MergedEvenScan CollatzConjecture.OriginalPaidRayResidual
open CollatzConjecture.Row314SeedContraction (Live314 parent)

/-- Bounded equal-clock merger test at `parent h = 82 + 288 * h`. -/
def mergedTest (h : ℕ) : Bool :=
  lockDiag 448 (82 + 288 * h) (9 * (82 + 288 * h) - 1)

/-- Bounded anti-phase test at `parent h` (see `mergedTest`). -/
def antiTest (h : ℕ) : Bool :=
  lockAnti 448 (82 + 288 * h) (9 * (82 + 288 * h) - 1)

/-- Decidable residue form of `Live314` below 20000. -/
def liveB (h : ℕ) : Bool := decide (h % 32 ≠ 25 ∧ h % 16 ≠ 11)

/-- Bool census test: `Live314` holds and the parents do not merge. -/
def censusB (h : ℕ) : Bool := liveB h && !mergedTest h

/-- Number of census hits in height class `h % 16 = s` below 20000. -/
def classLiveCount (s : ℕ) : ℕ :=
  ((List.range 1250).map (fun j => 16 * j + s)).countP censusB

/-- Below 20000 the existential `Live314` clause cannot fire, so
`Live314` is exactly the residue test. -/
theorem live314_iff_liveB {h : ℕ} (hh : h < 20000) :
    Live314 h ↔ liveB h = true := by
  have hmod : h % 131072 ≠ 121363 := by
    have hlt : h % 131072 = h := Nat.mod_eq_of_lt (by omega)
    omega
  have hnex := CollatzConjecture.Live314Exclusions.not_exists_clause_of_mod hmod
  rw [CollatzConjecture.Live314Exclusions.live314_iff_residues]
  simp only [liveB, decide_eq_true_eq]
  exact ⟨fun hh' => ⟨hh'.1, hh'.2.1⟩, fun hh' => ⟨hh'.1, hh'.2, hnex⟩⟩

/-- Bridge: given the entry dichotomy at `h`, the Bool census test
decides `Live314 h ∧ ¬ Merged (parent h)`. -/
theorem censusB_iff_of_entry {h : ℕ}
    (hlive : Live314 h ↔ liveB h = true)
    (entry : mergedTest h = true ∨ antiTest h = true) :
    censusB h = true ↔ Live314 h ∧ ¬ Merged (parent h) := by
  constructor
  · intro hc
    have hliveB : liveB h = true := by
      cases hb : liveB h with
      | false => simp [censusB, hb] at hc
      | true => rfl
    have hm : mergedTest h = false := by
      cases hb : mergedTest h with
      | false => rfl
      | true => simp [censusB, hb] at hc
    refine ⟨hlive.mpr hliveB, ?_⟩
    rcases entry with h1 | h1
    · simp [h1] at hm
    · obtain ⟨u, -, hu⟩ := lockAnti_spec h1
      intro hhM
      have hM' : ∃ w, shortcutStep^[w] (82 + 288 * h) =
          shortcutStep^[w] (9 * (82 + 288 * h) - 1) := hhM
      exact (not_merged_of_anti hu) hM'
  · rintro ⟨hl, hnm⟩
    have hm : mergedTest h = false := by
      cases hmt : mergedTest h with
      | false => rfl
      | true =>
        obtain ⟨w, -, hw⟩ := lockDiag_spec hmt
        have hM : Merged (parent h) := ⟨w, hw⟩
        exact absurd hM hnm
    simp [censusB, hlive.mp hl, hm]


/-- Entry dichotomy on class `h % 16 = 0` (see file header). -/
theorem entry_0 : ∀ j < 1250, mergedTest (16 * j + 0) = true ∨
    antiTest (16 * j + 0) = true := by decide

/-- Entry dichotomy on class `h % 16 = 1`. -/
theorem entry_1 : ∀ j < 1250, mergedTest (16 * j + 1) = true ∨
    antiTest (16 * j + 1) = true := by decide

/-- Entry dichotomy on class `h % 16 = 2`. -/
theorem entry_2 : ∀ j < 1250, mergedTest (16 * j + 2) = true ∨
    antiTest (16 * j + 2) = true := by decide

/-- Entry dichotomy on class `h % 16 = 3`. -/
theorem entry_3 : ∀ j < 1250, mergedTest (16 * j + 3) = true ∨
    antiTest (16 * j + 3) = true := by decide

/-- Census count in class `h % 16 = 0` below 20000: 520 of 1250. -/
theorem classLiveCount_0 : classLiveCount 0 = 520 := by decide

/-- Census count in class `h % 16 = 1` below 20000: 489 of 1250. -/
theorem classLiveCount_1 : classLiveCount 1 = 489 := by decide

/-- Census count in class `h % 16 = 2` below 20000: 458 of 1250. -/
theorem classLiveCount_2 : classLiveCount 2 = 458 := by decide

/-- Census count in class `h % 16 = 3` below 20000: 489 of 1250. -/
theorem classLiveCount_3 : classLiveCount 3 = 489 := by decide

/-- On class `h % 16 = 0` below 20000 the Bool census test is the
landed predicate `Live314 ∧ ¬ Merged (parent ·)`. -/
theorem census_iff_class_0 {j : ℕ} (hj : j < 1250) :
    censusB (16 * j + 0) = true ↔
      Live314 (16 * j + 0) ∧ ¬ Merged (parent (16 * j + 0)) :=
  censusB_iff_of_entry (live314_iff_liveB (by omega)) (entry_0 j hj)

/-- On class `h % 16 = 1` below 20000 (see `census_iff_class_0`). -/
theorem census_iff_class_1 {j : ℕ} (hj : j < 1250) :
    censusB (16 * j + 1) = true ↔
      Live314 (16 * j + 1) ∧ ¬ Merged (parent (16 * j + 1)) :=
  censusB_iff_of_entry (live314_iff_liveB (by omega)) (entry_1 j hj)

/-- On class `h % 16 = 2` below 20000 (see `census_iff_class_0`). -/
theorem census_iff_class_2 {j : ℕ} (hj : j < 1250) :
    censusB (16 * j + 2) = true ↔
      Live314 (16 * j + 2) ∧ ¬ Merged (parent (16 * j + 2)) :=
  censusB_iff_of_entry (live314_iff_liveB (by omega)) (entry_2 j hj)

/-- On class `h % 16 = 3` below 20000 (see `census_iff_class_0`). -/
theorem census_iff_class_3 {j : ℕ} (hj : j < 1250) :
    censusB (16 * j + 3) = true ↔
      Live314 (16 * j + 3) ∧ ¬ Merged (parent (16 * j + 3)) :=
  censusB_iff_of_entry (live314_iff_liveB (by omega)) (entry_3 j hj)


end CollatzConjecture.Live314NotMergedCensus
