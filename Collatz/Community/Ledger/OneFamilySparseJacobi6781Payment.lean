import Collatz.Community.Ledger.OneFamilySparsePairTwoPoint

namespace CollatzConjecture.OneFamilySparseJacobi6781Payment
open HeightOneSparseJacobiOriginal (Accepts actual_membership)
open TriplingOneFamilySparseRequests (Q)
open private label from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
open OneFamilySparsePairTwoPoint (Checks all_cofactors)
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

private theorem from_reading {b r h : ℕ} (hit : Accepts b r (2^h)) :
    ∃ k, b = r+2^h*k := by
  have equivalence := actual_membership b r h 0
  simp only [pow_zero, Nat.mul_one] at equivalence
  exact equivalence.mp hit

private theorem labels {r s h : ℕ} (pos : 0<r) (div : 2^h∣s) (checks : Checks r s h)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ) : Q P (r+s*k) := by
  let b := r+s*k
  have meet : shortcutStep^[h] b = shortcutStep^[h] (9*b-1) :=
    all_cofactors (base:=r) (stride:=s) (h:=h) pos div checks k
  exact (label inv h b).trans ((Iff.of_eq (congrArg P meet)).trans ((label inv h (9*b-1)).symm))

private theorem computed : Checks 2032970 (2^21) 21 := by
  unfold Checks
  constructor <;> decide +kernel

/-- The positive-degree Jacobi charge selects a 21-clock merger on every cofactor. -/
theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (b : ℕ)
    (hit : Accepts b 2032970 (2^21)) : Q P b := by
  obtain ⟨k,rfl⟩ := from_reading (b:=b) (r:=2032970) (h:=21) hit
  exact labels (r:=2032970) (s:=2^21) (h:=21) (by decide) (dvd_refl _) computed inv k

#print axioms paid
end CollatzConjecture.OneFamilySparseJacobi6781Payment
