import Mathlib
import Collatz.Community.Ledger.ConventionInvariance

/-!
Disjoint-union split companion to `ConventionInvariance.lean`
(lean-bc8b6de09dba, landed 63ef1c004a6b4068b024f8c909dbe78c).
Abstract finite weighted-average algebra over `ℚ` only: subwindow
weighted means recombine exactly to the full-window mean.
Consumer: mig105 full-window vs subwindow pricing.
No Collatz-specific claim.
-/

namespace ConventionInvarianceUnion

open Finset

/-- Total weight splits over a disjoint union. -/
theorem weight_union {ι : Type*} [DecidableEq ι] {s t : Finset ι} (h : Disjoint s t)
    (w : ι → ℚ) :
    (∑ i ∈ s ∪ t, w i) = (∑ i ∈ s, w i) + (∑ i ∈ t, w i) :=
  Finset.sum_union h

/-- Weighted value sum splits over a disjoint union. -/
theorem weighted_sum_union {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (h : Disjoint s t) (w sel : ι → ℚ) :
    (∑ i ∈ s ∪ t, w i * sel i)
      = (∑ i ∈ s, w i * sel i) + (∑ i ∈ t, w i * sel i) :=
  Finset.sum_union h

/-- The full-window weighted mean is the total-weight-weighted
combination of the two subwindow means. -/
theorem mean_union {ι : Type*} [DecidableEq ι] {s t : Finset ι} (h : Disjoint s t)
    (w sel : ι → ℚ) (hs : (∑ i ∈ s, w i) ≠ 0)
    (ht : (∑ i ∈ t, w i) ≠ 0)
    (hst : (∑ i ∈ s, w i) + (∑ i ∈ t, w i) ≠ 0) :
    (∑ i ∈ s ∪ t, w i * sel i) / (∑ i ∈ s ∪ t, w i)
      = ((∑ i ∈ s, w i) * ((∑ i ∈ s, w i * sel i) / (∑ i ∈ s, w i))
          + (∑ i ∈ t, w i) * ((∑ i ∈ t, w i * sel i) / (∑ i ∈ t, w i)))
        / ((∑ i ∈ s, w i) + (∑ i ∈ t, w i)) := by
  rw [weighted_sum_union h, weight_union h]
  field_simp

/-- Singleton window mean is the single value. -/
theorem mean_singleton {ι : Type*} [DecidableEq ι] (i : ι) (w sel : ι → ℚ)
    (hw : w i ≠ 0) :
    (∑ j ∈ ({i} : Finset ι), w j * sel j)
        / (∑ j ∈ ({i} : Finset ι), w j) = sel i := by
  simp [hw]

/-- Adding a zero-weight index does not move the weighted mean. -/
theorem mean_insert_zero_weight {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι}
    (hi : i ∉ s) (w sel : ι → ℚ) (hw : w i = 0)
    (hW : (∑ j ∈ s, w j) ≠ 0) :
    (∑ j ∈ insert i s, w j * sel j) / (∑ j ∈ insert i s, w j)
      = (∑ j ∈ s, w j * sel j) / (∑ j ∈ s, w j) := by
  rw [Finset.sum_insert hi, Finset.sum_insert hi, hw]
  simp

end ConventionInvarianceUnion
