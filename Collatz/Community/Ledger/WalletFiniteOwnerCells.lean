import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
namespace CollatzConjecture.WalletFiniteOwnerCells
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 4000

structure Chart where
  den : ℕ
  minus : ℕ
  plus : ℕ
  t : ℕ
  dyadic : ℕ
  residue : ℕ
  initialU : ℕ
  owner : Form
  donor : Form
  rate : ℕ
  ticket : ℕ
  modulus : ℕ
  cross : Bool
  d1 : ℕ
  d2 : ℕ
  o1 : ℕ
  o2 : ℕ

def side (c : Bool) (f : Form) := if c then upper f else f
def valSide (c : Bool) (b : ℕ) := if c then 9*b-1 else b
def Valid (r : Chart) : Prop :=
  0<r.donor.constant ∧ 0<r.owner.constant ∧ r.owner.constant<r.owner.slope ∧
  r.owner.constant%r.dyadic=r.residue ∧ r.owner.slope=r.dyadic*3^r.t ∧
  Nat.Coprime r.dyadic (3^r.t) ∧ Nat.gcd (3^r.t) r.den=1 ∧
  r.den*r.owner.constant+r.minus=r.plus+3^r.t*r.initialU ∧
  r.donor.constant%r.modulus=r.ticket ∧ r.donor.slope%r.modulus=0 ∧
  r.donor.constant<r.rate*r.owner.constant ∧ r.donor.slope≤r.rate*r.owner.slope ∧
  2^r.d1∣r.donor.slope ∧ 2^r.d2∣(upper r.donor).slope ∧
  2^r.o1∣(side r.cross r.owner).slope ∧ 2^r.o2∣(side (!r.cross) r.owner).slope ∧
  endpoint r.donor r.d1=endpoint (side r.cross r.owner) r.o1 ∧
  endpoint (upper r.donor) r.d2=endpoint (side (!r.cross) r.owner) r.o2
instance (r : Chart) : Decidable (Valid r) := by unfold Valid; infer_instance

private theorem side_value (b : Bool) (f : Form) (k : ℕ) (pos : 0<f.constant) :
    value (side b f) k = valSide b (value f k) := by
  cases b
  · rfl
  · exact upper_value f k pos

theorem delivers (r : Chart) (v : Valid r) {O u : ℕ}
    (cls : O%r.dyadic=r.residue) (reg : r.den*O+r.minus=r.plus+3^r.t*u) :
    ∃ d, 0<d ∧ d%r.modulus=r.ticket ∧ d<r.rate*O ∧
      shortcutStep^[r.d1] d=shortcutStep^[r.o1] (valSide r.cross O) ∧
      shortcutStep^[r.d2] (9*d-1)=shortcutStep^[r.o2] (valSide (!r.cross) O) := by
  obtain ⟨dp,op,ob,oc,os,cop,gcd,ub,dt,ds,price,stride,p1,p2,p3,p4,lo,hi⟩ := v
  have mod1 : O ≡ r.owner.constant [MOD r.dyadic] := cls.trans oc.symm
  have mod2 : O ≡ r.owner.constant [MOD 3^r.t] := by
    apply Nat.ModEq.cancel_left_of_coprime gcd
    apply Nat.ModEq.add_right_cancel' r.minus
    change (r.den*O+r.minus)%(3^r.t)=(r.den*r.owner.constant+r.minus)%(3^r.t)
    rw [reg,ub]
    simp
  have modBoth := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨mod1,mod2⟩
  rw [←os] at modBoth
  let k := O/r.owner.slope
  have loc : O=value r.owner k := by
    have form := Nat.mod_add_div O r.owner.slope
    have h : O%r.owner.slope=r.owner.constant := Eq.trans modBoth (Nat.mod_eq_of_lt ob)
    rw [h] at form
    exact form.symm
  rw [loc]
  refine ⟨value r.donor k,by unfold value; omega,?_,?_,?_,?_⟩
  · unfold value
    rw [Nat.add_mod,Nat.mul_mod,ds,dt];simp [dt.symm]
  · unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le price (Nat.mul_le_mul_right _ stride)
  · rw [←side_value _ _ _ op,endpoint_value _ _ _ p1,endpoint_value _ _ _ p3,lo]
  · rw [←upper_value _ _ dp,←side_value _ _ _ op,endpoint_value _ _ _ p2,endpoint_value _ _ _ p4,hi]
#print axioms delivers
end CollatzConjecture.WalletFiniteOwnerCells
