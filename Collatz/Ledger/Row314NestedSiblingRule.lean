import Collatz.Ledger.Row314RecursiveTerminalRays
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

namespace CollatzConjecture.Row314NestedSiblingRule
open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim)
open AffineHelperChain (Chain)
open Row314CommonRank (Guard Below parent)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314BatchSiblingCircuits (Bounds stock)
open Row314RecursiveTerminalRays (Ray)
open Row314OwnTwoLift (OwnOne)
open Row314CompFiveLocate (pick)
open ThreeLowPairRank (Q)
open private oneLower from Collatz.Ledger.Row314BatchSiblingCircuits
set_option exponentiation.threshold 2048

abbrev Base (extra : ℕ → Prop) :=
  Row314CostedPointed.Residual Row314FootRank.high fee Shield Keep extra
noncomputable abbrev Mark (extra : ℕ → Prop) :=
  Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra
noncomputable abbrev price (extra : ℕ → Prop) :=
  Row314CostedPointed.weight Row314FootRank.high fee Shield Keep extra

def Owner (extra : ℕ → Prop) (i : ℕ) (d : Claim) (h z : ℕ) : Prop :=
  Guard h ∧ Base extra h ∧ h%8=7 ∧ pick (h/8)=some ⟨i,d,z⟩

def Sourced (extra : ℕ → Prop) (C : Chain) (i : ℕ) (d : Claim) (b : ℕ) : Prop :=
  ∃ h z, Owner extra i d h z ∧ b=value C.caller z

def Certificate (C : Chain) (i : ℕ) (d : Claim) : Prop :=
  C.Valid ∧ C.Small ∧ Ray i C.caller ∧ Bounds d C.caller ∧
    ∀ g∈C.hops, Ray i g.form ∧ Bounds d g.form

theorem mark {extra : ℕ → Prop} (includes : ∀ h, Row314BatchPointed.Extra h → extra h)
    {i : ℕ} {d : Claim} {h z : ℕ} (owner : Owner extra i d h z) {f : Form}
    (terminal : Ray i f) (bounds : Bounds d f) : Mark extra (value f z) := by
  obtain ⟨guard,res,five,selected⟩ := owner
  obtain ⟨contact,chosen,_,address,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [selected] at chosen
  cases Option.some.inj chosen
  have same : value d.form z=parent h := address.trans (by unfold parent; omega)
  obtain ⟨one,flat,base,sl,bc,bs⟩ := bounds
  have phase : value f z%147456=f.constant%147456 := by
    unfold value; simp [Nat.add_mod,Nat.mul_mod,flat]
  obtain ⟨phaseOne,safe⟩ := one
  have own : OwnOne (value f z) := by constructor <;> omega
  have cap : value f z ≤ d.fee*parent h := by
    rw [←same]; unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add bc (Nat.mul_le_mul_right z bs)
  have large : 2^35*parent h ≤ value f z := by
    rw [←same]; unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add base (Nat.mul_le_mul_right z sl)
  have orig : Row314BatchPointed.Residual h :=
    ⟨res.1,res.2.1,res.2.2.1,res.2.2.2.1,fun p => res.2.2.2.2 (includes h p)⟩
  have expensive : stock (parent h) ≤ stock (value f z) := calc
    _ ≤ 2^65*parent h := Row314BatchSiblingCircuits.fiveUpper guard orig five
    _ = 2^30*(2^35*parent h) := by rw [←Nat.mul_assoc]; rfl
    _ ≤ 2^30*value f z := Nat.mul_le_mul_left _ large
    _ ≤ _ := oneLower _ own.1
  exact ⟨own,h,guard,res,five,⟨⟨i,d,z⟩,selected,Row314RecursiveTerminalRays.used terminal z,cap⟩,expensive⟩

/-- Every helper and the caller itself qualify at the original selected owner.
This applies to arbitrary dependency depth and to paths crossing reference branches. -/
theorem pay {extra P : ℕ → Prop} (includes : ∀ h, Row314BatchPointed.Extra h → extra h)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {i b : ℕ} {d : Claim} {C : Chain}
    (cert : Certificate C i d) (source : Sourced extra C i d b)
    (below : Below (price extra) P b) : Q P b := by
  classical
  obtain ⟨h,z,owner,rfl⟩ := source
  obtain ⟨valid,small,caller,cb,helpers⟩ := cert
  have cl : price extra (value C.caller z)=value C.caller z :=
    Row314CostlyTerminalLift.at_discount (mark includes owner caller cb)
  apply C.pay inv valid z _ below
  intro g mem
  obtain ⟨pos,lt,row⟩ := C.small_values small z g mem
  obtain ⟨ray,gd⟩ := helpers g mem
  have gl : price extra (value g.form z)=value g.form z :=
    Row314CostlyTerminalLift.at_discount (mark includes owner ray gd)
  exact ⟨pos,row,gl.trans_lt (lt.trans_eq cl.symm)⟩

#print axioms mark
#print axioms pay
end CollatzConjecture.Row314NestedSiblingRule
