-- R=201 mod512 forest bridge discharge (part lean-2147063d1c54;
-- payload n-a8c386b81f, pool n-9cc7af5aae translated, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.Row314DirectSupport
import Collatz.Community.Ledger.Row314Floor127PromotionAudit
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.Row314LocalizedFootprints

namespace CollatzConjecture.R201ReceiptsCalled
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)

theorem mod_add_mul {a b m : Nat} (h : b % m = 0) (z : Nat) :
    (a + b * z) % m = a % m := by
  obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero h
  rw [hu]
  show (a + (m * u) * z) % m = a % m
  rw [show (m * u) * z = m * (u * z) by rw [Nat.mul_assoc],
    Nat.add_mul_mod_self_left]

theorem affine_eq {gc gs beta alpha z : Nat} :
    gc + gs * beta + (gs * alpha) * z = gc + gs * (beta + alpha * z) := by
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

/-- Foot congruence from a CompanionBook gate, packaged. -/
theorem foot_of_gate {footgs : List Gate}
    (book : Row314FootRank.CompanionBook footgs)
    {fg : Gate} (fmem : fg ∈ footgs)
    {c s : Nat}
    (hc : c % fg.form.slope = fg.form.constant % fg.form.slope)
    (hs : s % fg.form.slope = 0) (z : Nat) :
    Row314FootRank.Foot (c + s * z) :=
  ⟨footgs, book, fg, fmem, by
    rw [show c + s * z = c + s * z from rfl, mod_add_mul hs z, hc]⟩

/-- Generic Called receipt: helper is the Paired gate value at
    t = beta + alpha*z and the caller value there is Foot via the
    named CompanionBook gate, hence Called, hence Floor LowDonors. -/
theorem called_floor {f : Form} {gs : List Gate}
    (paired : Row314FootCallerCheap.Paired f gs) {g : Gate} (mem : g ∈ gs)
    {footgs : List Gate} (book : Row314FootRank.CompanionBook footgs)
    {fg : Gate} (fmem : fg ∈ footgs)
    {c s beta alpha : Nat}
    (hc : c = g.form.constant + g.form.slope * beta)
    (hs : s = g.form.slope * alpha)
    (footc : (f.constant + f.slope * beta) % fg.form.slope
      = fg.form.constant % fg.form.slope)
    (foots : (f.slope * alpha) % fg.form.slope = 0) (z : Nat) :
    Floor LowDonors (c + s * z) := by
  unfold Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors
  refine Or.inl (Or.inl ⟨f, gs, paired, g, mem, beta + alpha * z, ?_, ?_⟩)
  · refine ⟨footgs, book, fg, fmem, ?_⟩
    show value f (beta + alpha * z) % fg.form.slope
      = fg.form.constant % fg.form.slope
    unfold value
    rw [show f.constant + f.slope * (beta + alpha * z)
        = (f.constant + f.slope * beta) + (f.slope * alpha) * z from
      (affine_eq (gc := f.constant) (gs := f.slope)).symm,
      mod_add_mul foots z, footc]
  · show c + s * z = value g.form (beta + alpha * z)
    unfold value
    rw [hc, hs, affine_eq]

/-- Direct receipt: affine containment in a DirectSupport gate. -/
theorem direct_floor {gc gs c s beta alpha : Nat}
    (donor : ∀ t : Nat, Row314DirectSupport.Donors (gc + gs * t))
    (hc : c = gc + gs * beta) (hs : s = gs * alpha) (z : Nat) :
    Floor LowDonors (c + s * z) := by
  unfold Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors
  refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
  rw [hc, hs, affine_eq]
  exact donor _

/-- Floor127 receipt: helper is caller t = beta + alpha*z and
    buyer t is Foot via the named CompanionBook gate, hence
    Floor LowDonors by previous_floor. -/
theorem floor127_floor {footgs : List Gate}
    (book : Row314FootRank.CompanionBook footgs)
    {fg : Gate} (fmem : fg ∈ footgs)
    {c s beta alpha : Nat}
    (hc : c = 36658 + 82944 * beta) (hs : s = 82944 * alpha)
    (footc : (65170 + 147456 * beta) % fg.form.slope
      = fg.form.constant % fg.form.slope)
    (foots : (147456 * alpha) % fg.form.slope = 0) (z : Nat) :
    Floor LowDonors (c + s * z) := by
  have hfoot : Row314FootRank.Foot
      (Row314Floor127PromotionAudit.buyer (beta + alpha * z)) := by
    rw [Row314Floor127PromotionAudit.buyer_chart]
    have h := foot_of_gate book fmem footc foots z
    rwa [affine_eq] at h
  have h := Row314Floor127PromotionAudit.previous_floor hfoot
  rwa [Row314Floor127PromotionAudit.caller_chart, ← affine_eq,
    ← hc, ← hs] at h

#print axioms called_floor
#print axioms direct_floor
#print axioms floor127_floor
end CollatzConjecture.R201ReceiptsCalled
