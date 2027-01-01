import Collatz.Community.Ledger.Other36AuditCore

/- Other36 (lean-613c470554b2), staged seventh slice.
   Exhaustion-equivalence and mass upper-audit layer over the
   landed audit core: all 36 rays certified iff no ray is open,
   some ray open iff fewer than 36 are certified, a uniform
   per-ray mass cap bounds the total by 36 * M, and merging two
   families with no open rays leaves no open rays. NOT
   established here: the concrete chart/price table,
   intersections in situ, transported premises, or certified
   mass per ray. Collatz is not proved. -/

namespace CollatzConjecture.Other36ExhaustCore

open CollatzConjecture.Other36TransportCore
open CollatzConjecture.Other36AuditCore

/-- All 36 rays certified iff no ray is open. -/
theorem certified_eq_36_iff {Cert : ℕ → Prop} [DecidablePred Cert] :
    (rays36.filter Cert).card = 36 ↔
      (rays36.filter (fun r => ¬ Cert r)).card = 0 := by
  have h := open_add_certified (Cert := Cert)
  omega

/-- Some ray open iff fewer than 36 rays are certified. -/
theorem open_pos_iff {Cert : ℕ → Prop} [DecidablePred Cert] :
    0 < (rays36.filter (fun r => ¬ Cert r)).card ↔
      (rays36.filter Cert).card < 36 := by
  have h := open_add_certified (Cert := Cert)
  omega

/-- Uniform per-ray mass cap gives the total upper audit bound. -/
theorem total_mass_le {mass : ℕ → ℚ} {M : ℚ}
    (h : ∀ r ∈ rays36, mass r ≤ M) :
    ∑ r ∈ rays36, mass r ≤ 36 * M := by
  have hcard : rays36.card = 36 := rays36_card
  calc ∑ r ∈ rays36, mass r ≤ ∑ _r ∈ rays36, M :=
        Finset.sum_le_sum h
    _ = 36 * M := by rw [Finset.sum_const, hcard]; simp

/-- Merging cannot create an open ray: if the first family has
    none open, the merge has none open. -/
theorem open_merge_eq_zero {CertA CertB : ℕ → Prop}
    [DecidablePred CertA] [DecidablePred CertB]
    (h : (rays36.filter (fun r => ¬ CertA r)).card = 0) :
    (rays36.filter (fun r => ¬ (CertA r ∨ CertB r))).card = 0 := by
  have hle := open_merge_card_le (CertA := CertA) (CertB := CertB)
  omega

/-- Package: full certification plus the mass upper bound. -/
theorem exhaust_package {Cert : ℕ → Prop} [DecidablePred Cert]
    {mass : ℕ → ℚ} {M : ℚ}
    (hopen : (rays36.filter (fun r => ¬ Cert r)).card = 0)
    (hmass : ∀ r ∈ rays36, mass r ≤ M) :
    (rays36.filter Cert).card = 36 ∧
      ∑ r ∈ rays36, mass r ≤ 36 * M :=
  ⟨certified_eq_36_iff.mpr hopen, total_mass_le hmass⟩

end CollatzConjecture.Other36ExhaustCore
