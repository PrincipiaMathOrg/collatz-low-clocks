import Collatz.Community.Ledger.OneFamilySparseTwoSiblings
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal

namespace CollatzConjecture.OneFamilySparse12206Direct5884
open TriplingOneFamilySparseRequests (Q)
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000


private def coeff (a s h : ℕ) :=
  (shortcutStep^[h] a, shortcutSlope h a*(s/2^h))

private theorem affine (a s h t : ℕ) (stride : 2^h ∣ s) :
    shortcutStep^[h] (a+s*t) = (coeff a s h).1+(coeff a s h).2*t := by
  obtain ⟨r,rfl⟩ := stride
  unfold coeff
  rw [Nat.mul_assoc,shortcutIterate_add_pow,
      Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide) : 0 < 2^h)]
  simp only [Nat.mul_assoc]

private theorem row (a s h x d j : ℕ) (stride : 2^h ∣ s) (checked : coeff a s h = (x,d)) :
    shortcutStep^[h] (a+s*j) = x+d*j := by
  rw [affine _ _ _ _ stride,checked]

def buyer (j : ℕ) := 8997765903514+1804916577278084440802923118592*j

theorem pair (j : ℕ) :
    shortcutStep^[91] (buyer j) = shortcutStep^[91] (9*buyer j-1) := by
  have lo := row 8997765903514 1804916577278084440802923118592 91 397649 79766443076872509863361 j
    (by decide +kernel) (by decide +kernel)
  have hi := row 80979893131625 16244249195502759967226308067328 91 397649 79766443076872509863361 j
    (by decide +kernel) (by decide +kernel)
  have form : 9*buyer j-1 = 80979893131625+16244249195502759967226308067328*j := by unfold buyer; omega
  rw [form]
  exact lo.trans hi.symm

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ h x : ℕ, P x ↔ P (shortcutStep^[h] x)
  | 0, _ => Iff.rfl
  | h+1, x => by rw [Function.iterate_succ_apply]; exact (inv x).trans (along inv h _)

theorem original {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (j : ℕ) : Q P (buyer j) := by
  have eqn := along inv 91 (buyer j)
  rw [pair j] at eqn
  exact eqn.trans (along inv 91 (9*buyer j-1)).symm

theorem literal {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ}
    (hit : HeightOneSparseJacobiOriginal.Accepts b 8997765903514 (2^91*3^6)) : Q P b := by
  obtain ⟨j,rfl⟩ := (HeightOneSparseJacobiOriginal.actual_membership _ _ 91 6).mp hit
  exact original inv j

#print axioms pair
#print axioms original
#print axioms literal
end CollatzConjecture.OneFamilySparse12206Direct5884
