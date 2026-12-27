import Collatz.Community.Ledger.Other36MergeCore

/- Other36 off-ray table (lean-613c470554b2), staged sixth slice.
   Audit layer over the landed merge core: total merged mass is
   the sum of the family totals, open-ray count after merging is
   at most each family's open count, certified-ray count after
   merging is at least each family's, and a uniform per-ray mass
   bound on the merge gives the total-mass audit bound.
   NOT established: the concrete chart/price table, Shield or
   CheapSix intersections in situ, transported premises, or
   certified mass per ray. Collatz is not proved. -/

namespace CollatzConjecture.Other36AuditCore

open CollatzConjecture.Other36TransportCore
open CollatzConjecture.Other36DensityCore
open CollatzConjecture.Other36MergeCore

/-- Total merged mass is the sum of the family totals. -/
theorem total_mass_merge (massA massB : ℕ → ℚ) :
    (∑ r ∈ rays36, (massA r + massB r)) =
      (∑ r ∈ rays36, massA r) + (∑ r ∈ rays36, massB r) :=
  Finset.sum_add_distrib

/-- Open-ray count after merging is at most the first family's
    open count. -/
theorem open_merge_card_le {CertA CertB : ℕ → Prop}
    [DecidablePred CertA] [DecidablePred CertB] :
    (rays36.filter (fun r => ¬ (CertA r ∨ CertB r))).card ≤
      (rays36.filter (fun r => ¬ CertA r)).card :=
  Finset.card_le_card open_merge_subset

/-- Certified-ray count after merging is at least the first
    family's certified count. -/
theorem certified_merge_card_ge {CertA CertB : ℕ → Prop}
    [DecidablePred CertA] [DecidablePred CertB] :
    (rays36.filter CertA).card ≤
      (rays36.filter (fun r => CertA r ∨ CertB r)).card := by
  apply Finset.card_le_card
  intro r hr
  simp only [Finset.mem_filter] at hr ⊢
  exact ⟨hr.1, Or.inl hr.2⟩

/-- Uniform per-ray merged-mass bound gives the total audit
    bound 36 * m. -/
theorem total_mass_ge {massA massB : ℕ → ℚ} {m : ℚ}
    (h : ∀ r ∈ rays36, m ≤ massA r + massB r) :
    36 * m ≤ ∑ r ∈ rays36, (massA r + massB r) := by
  have hcard : rays36.card = 36 := rays36_card
  calc 36 * m = ∑ _r ∈ rays36, m := by
        rw [Finset.sum_const, hcard]
        simp
    _ ≤ ∑ r ∈ rays36, (massA r + massB r) := Finset.sum_le_sum h

/-- Open plus certified counts exhaust the 36 rays. -/
theorem open_add_certified {Cert : ℕ → Prop} [DecidablePred Cert] :
    (rays36.filter (fun r => ¬ Cert r)).card +
      (rays36.filter Cert).card = 36 := by
  have h := Finset.card_filter_add_card_filter_not
    (s := rays36) (p := Cert)
  rw [rays36_card] at h
  omega

end CollatzConjecture.Other36AuditCore
