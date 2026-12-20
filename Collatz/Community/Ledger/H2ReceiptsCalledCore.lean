-- Receipt discharge for kelvinleung's 69-leaf odd-t h=2 forest
-- (n-1c7b7ea2eb; assembly n-5747b5d7cb; part lean-4ca348f94da8).
-- Verification/formalization only, not a new mechanism. No callback
-- is discharged by these files alone: they prove the hfloor input to
-- H2ForestBridge.supports_of_floor; Remaining composition via
-- pay_if_original is separate.
import Collatz.Community.Ledger.H2ForestData
import Collatz.Community.Ledger.Row314DirectSupport
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.Row314LocalizedFootprints

namespace CollatzConjecture.H2ReceiptsCalled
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

/-- Direct receipt: affine containment in DirectSupport gate0. -/
theorem direct_floor {c s beta alpha : Nat}
    (hc : c = 31129325362 + 19327352832 * beta)
    (hs : s = 19327352832 * alpha) (z : Nat) :
    Floor LowDonors (c + s * z) := by
  unfold Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors
  refine Or.inl (Or.inr (Or.inr (Or.inl ?_)))
  rw [hc, hs, affine_eq]
  exact Row314DirectSupport.Donors.gate0 _
end CollatzConjecture.H2ReceiptsCalled
