-- R=201 mod512 forest bridge discharge (part lean-2147063d1c54;
-- payload n-a8c386b81f, pool n-9cc7af5aae translated, kelvinleung component
-- method; H2 receipt pattern lean-4ca348f94da8). Verification /
-- formalization only, not a new mechanism. No callback is
-- discharged by these files alone: Supports on this family still
-- composes into Row314Ray40ThreeGates.Remaining via
-- pay_if_original, and deusalter lean-55665fb21bb7 (all R ray 40) /
-- kelvinleung lean-5e87057a20e0 (single-rank) are not duplicated.
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314LocalizedFootprints

namespace CollatzConjecture.R201ReceiptsInterior
open Row314FootInterior (Receipt)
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

/-- Generic Interior receipt: affine containment in a PathData gate
    gives JointInterior.Donors, hence Floor LowDonors. -/
theorem interior_floor {rs : List Receipt}
    (tag : Row314JointInterior.PathData rs) {r : Receipt} (mem : r ∈ rs)
    {c s beta alpha : Nat}
    (hc : c = r.gate.form.constant + r.gate.form.slope * beta)
    (hs : s = r.gate.form.slope * alpha) (z : Nat) :
    Floor LowDonors (c + s * z) := by
  unfold Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors
  refine Or.inl (Or.inr (Or.inl ⟨rs, tag, r, mem, ?_⟩))
  rw [hc, hs, affine_eq]
  exact mod_add_mul (Nat.mod_self _) _

#print axioms interior_floor
end CollatzConjecture.R201ReceiptsInterior
