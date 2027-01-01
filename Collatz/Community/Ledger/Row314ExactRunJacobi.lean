import Collatz.Community.Ledger.HeightOneJacobiChargeSeries
import Collatz.Community.Ledger.Row314ExactRunCatalogue

namespace CollatzConjecture.Row314ExactRunJacobi
open Row314ExactRunAddresses (SignedRow Valid d h)
open Row314ExactRunCatalogue (rows valid identify)
open HeightOneJacobiChargeSeries (observed atCharge)

abbrev buyer (u : ℕ) := 82 + 576 * u

/-- For a proposed signed run, inspect the coefficient at the actual buyer degree. -/
def Detected (r : SignedRow) (u : ℕ) : Prop :=
  observed (PowerSeries.coeff (buyer u) (atCharge (buyer r.start))) (576 * r.step)

private theorem width {r : SignedRow} (vr : Valid r) :
    576 * r.step = 2^(6+r.k+1+r.ell) * 3^2 := by
  rw [vr.2.2.2.1]
  simp only [d, h, pow_add, pow_one]
  ring

/-- A charged Fourier coefficient recognizes any proposed buyer progression of this width. -/
theorem at_progression (a m u k ell : ℕ) (width : 576*m = 2^k*3^ell) :
    observed (PowerSeries.coeff (buyer u) (atCharge (buyer a))) (576*m) ↔
      ∃ j, u = a + m*j := by
  rw [HeightOneJacobiChargeSeries.observed_iff, width, HeightOneBuyerCoefficient.selected_iff, ← width]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_⟩
    simp only [buyer, Nat.mul_assoc] at hj
    omega
  · rintro ⟨j, rfl⟩
    exact ⟨j, by unfold buyer; ring⟩

/-- The charged coefficient detects exactly the buyer progression, including its first term. -/
theorem reading_iff (r : SignedRow) (listed : r ∈ rows) (u : ℕ) :
    Detected r u ↔ ∃ j, u = r.start + r.step*j :=
  at_progression r.start r.step u _ _ (width (valid r listed).1)

/-- The single coefficient for this proposed row reads both physical valuation conditions. -/
theorem physical (r : SignedRow) (listed : r ∈ rows) (u : ℕ) :
    Detected r u ↔ ∃ a b : ℕ, 107+729*u = d r*a ∧ a%2=1 ∧ 1+a=h r*(2*b+1) := by
  rw [reading_iff r listed, identify r listed]
  constructor
  · rintro ⟨j, rfl⟩
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (valid r listed).1.2.2.1]
  · intro hit
    refine ⟨u/r.step, ?_⟩
    have hu := Nat.mod_add_div u r.step
    rw [hit] at hu
    exact hu.symm

/-- A proof for a funded progression applies at the very buyer where its coefficient was read. -/
theorem use_funded {r : SignedRow} {u : ℕ} {C : ℕ → Prop} (listed : r ∈ rows)
    (funded : ∀ j, C (buyer (r.start + r.step*j))) (hit : Detected r u) : C (buyer u) := by
  obtain ⟨j, rfl⟩ := (reading_iff r listed u).mp hit
  exact funded j

#print axioms reading_iff
#print axioms physical
#print axioms use_funded
end CollatzConjecture.Row314ExactRunJacobi
