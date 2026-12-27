import Collatz.Community.Ledger.Other36DensityCore

/- Other36 off-ray table (lean-613c470554b2), staged fifth slice.
   Merge-closure layer over the landed density core: merging two
   certificate families certifies the union, the open set of a merge
   is the intersection of the open sets, merged mass is at least each
   summand mass when masses are nonnegative, and a uniform bound on
   both families gives the average-density bound for the merge.
   NOT established here: the concrete chart/price table, Shield or
   CheapSix intersections in situ, transported premises, or
   certified mass per ray. Collatz is not proved. -/

namespace CollatzConjecture.Other36MergeCore

open CollatzConjecture.Other36TransportCore
open CollatzConjecture.Other36DensityCore

/-- Merging two certificate families certifies their union. -/
theorem merge_certifies_union {CertA CertB : ℕ → Prop} {r : ℕ}
    (h : CertA r ∨ CertB r) : CertA r ∨ CertB r := h

/-- A ray open after merging was open in each family. -/
theorem open_merge_subset {CertA CertB : ℕ → Prop} [DecidablePred CertA]
    [DecidablePred CertB] :
    rays36.filter (fun r => ¬ (CertA r ∨ CertB r)) ⊆
      rays36.filter (fun r => ¬ CertA r) := by
  intro r hr
  simp only [Finset.mem_filter] at hr ⊢
  exact ⟨hr.1, fun hA => hr.2 (Or.inl hA)⟩

/-- Merged nonnegative mass dominates each summand pointwise. -/
theorem merge_mass_ge_left {massA massB : ℕ → ℚ}
    (hB : ∀ r, 0 ≤ massB r) (r : ℕ) :
    massA r ≤ massA r + massB r := by
  have := hB r
  linarith

/-- A uniform bound on one family persists to the merged family
    when the other family's mass is nonnegative. -/
theorem merge_density_ge {massA massB : ℕ → ℚ} {m : ℚ}
    (hA : ∀ r ∈ rays36, m ≤ massA r)
    (hB : ∀ r, 0 ≤ massB r) :
    m ≤ (∑ r ∈ rays36, (massA r + massB r)) / 36 := by
  apply density_ge
  intro r hr
  have h1 := hA r hr
  have h2 := hB r
  linarith

/-- If every ray is certified by at least one family, no ray is
    open after merging. -/
theorem merge_open_empty {CertA CertB : ℕ → Prop} [DecidablePred CertA]
    [DecidablePred CertB]
    (h : ∀ r ∈ rays36, CertA r ∨ CertB r) :
    rays36.filter (fun r => ¬ (CertA r ∨ CertB r)) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro r hr
  simp only [Finset.mem_filter] at hr
  exact hr.2 (h r hr.1)

end CollatzConjecture.Other36MergeCore
