import Collatz.Community.Ledger.OneFamilySparseTwoSiblings
import Collatz.Community.Ledger.OneFamilySparseSubdivisionJacobi

namespace CollatzConjecture.OneFamilySparsePairTwoPoint
open private affine label from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
open HeightOneSparseJacobiOriginal (Accepts)
open TriplingOneFamilySparseRequests (Q)

/-- Two ordinary equality checks on the selected arithmetic progression. -/
def Checks (base stride h : ℕ) : Prop :=
  shortcutStep^[h] base = shortcutStep^[h] (9*base-1) ∧
  shortcutStep^[h] (base+stride) = shortcutStep^[h] ((9*base-1)+9*stride)

theorem all_cofactors {base stride h : ℕ} (pos : 0 < base) (div : 2^h ∣ stride)
    (checked : Checks base stride h) (v : ℕ) :
    shortcutStep^[h] (base+stride*v) = shortcutStep^[h] (9*(base+stride*v)-1) := by
  have div9 : 2^h ∣ 9*stride := dvd_mul_of_dvd_right div 9
  have upper : 9*(base+stride*v)-1 = (9*base-1)+(9*stride)*v := by
    rw [Nat.mul_add, ←Nat.mul_assoc]; omega
  have z1 := affine base stride h 0 div
  have z2 := affine (9*base-1) (9*stride) h 0 div9
  have o1 := affine base stride h 1 div
  have o2 := affine (9*base-1) (9*stride) h 1 div9
  simp only [Nat.mul_zero, Nat.add_zero] at z1 z2
  simp only [Nat.mul_one] at o1 o2
  have b := z1.symm.trans (checked.1.trans z2)
  have s := o1.symm.trans (checked.2.trans o2)
  rw [b] at s
  have ds := Nat.add_left_cancel s
  rw [upper,affine _ _ _ v div,affine _ _ _ v div9,b,ds]

theorem paid_by_reading {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B b a e k t r : ℕ} (buyer : B=b+2^a*3^e*t) (pos : 0 < b)
    (hit : Accepts B (b+2^a*3^e*r) (2^(a+k)*3^e))
    (verified : Checks (b+2^a*3^e*r) (2^(a+k)*3^e) (a+k)) : Q P B := by
  obtain ⟨v,hv⟩ := (OneFamilySparseSubdivisionJacobi.actual buyer).mp hit
  have eqn : B = (b+2^a*3^e*r)+(2^(a+k)*3^e)*v := by rw [buyer,hv,pow_add]; ring
  have meeting := all_cofactors (base:=b+2^a*3^e*r) (by omega)
    (dvd_mul_right (2^(a+k)) (3^e)) verified v
  rw [←eqn] at meeting
  exact (label inv (a+k) B).trans (meeting ▸ (label inv (a+k) (9*B-1)).symm)

#print axioms all_cofactors
#print axioms paid_by_reading
end CollatzConjecture.OneFamilySparsePairTwoPoint
