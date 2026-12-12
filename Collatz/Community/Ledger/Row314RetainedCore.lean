import Collatz.Community.Ledger.Row314PhysicalCore
import Collatz.Community.Ledger.OneFamilyRetainedSource

namespace CollatzConjecture.Row314RetainedCore
open ThreeHeightSixGateCertificates (Form value endpoint)
open Row314FourIntervalCore (Tree sub sub_value clock_label)
open Row314PhysicalCore (rows check path Pays)
open Row314CriticalTransfer (Inv)
open OneFamilyRetainedSource (Keep)
set_option maxRecDepth 90000
set_option maxHeartbeats 90000000

def audit : Tree → Form → Bool
  | .leaf i z j gs, x =>
    decide (0<z.constant ∧ z.constant<x.constant ∧ z.slope≤x.slope ∧ 2^i ∣ x.slope ∧ 2^j ∣ z.slope ∧
      ((z.constant%3≠0 ∧ z.slope%3=0) ∨ (z.constant%2=0 ∧ z.slope%2=0) ∨
      (3*z.constant+1<2*x.constant ∧ 3*z.slope≤2*x.slope))) &&
      check (endpoint z j) (endpoint x i) gs
  | .fork l r, x => audit l (sub x 0 2) && audit r (sub x 1 2)
  | .thirds l c r, x =>
    audit l (sub x 0 3) && audit c (sub x 1 3) && audit r (sub x 2 3)

def Descent (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∃ w, 0<w ∧ w < n ∧ Keep w ∧ (P n ↔ P w)

variable {P : ℕ → Prop} {n : ℕ} {x : Form}

theorem descend (inv : Inv P) {tr : Tree} (ok : audit tr x=true) (u : ℕ)
    (paid : Pays P (value x u) (rows tr x)) : Descent P (value x u) := by
  induction tr generalizing x u with
  | leaf i z j gs =>
    obtain ⟨small,linked⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨pos,lt,le,ai,bj,safe⟩ := of_decide_eq_true small
    have walk := path inv linked (f:=x) (t:=u) paid
    have eq := (clock_label inv x i u ai).trans (walk.trans (clock_label inv z j u bj).symm)
    have zp : 0 < value z u := by unfold value; omega
    have less : value z u < value x u := Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right u le)
    rcases safe with unit|even|scaled
    · exact ⟨_,zp,less,.inr (.inl (by
        unfold value
        rw [Nat.add_mod,Nat.mul_mod,unit.2,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
        exact unit.1)),eq⟩
    · exact ⟨_,zp,less,.inl (by
        unfold value
        rw [Nat.add_mod,Nat.mul_mod,even.2,zero_mul,Nat.zero_mod,add_zero,Nat.mod_mod]
        exact even.1),eq⟩
    by_cases ev : value z u%2=0
    · exact ⟨_,zp,less,.inl ev,eq⟩
    obtain ⟨strict,slope⟩ := scaled
    have cap : 3*value z u+1<2*value x u := by
      have ineq := Nat.mul_le_mul_right u slope
      rw [Nat.mul_assoc,Nat.mul_assoc] at ineq
      unfold value
      omega
    have h := inv (value z u)
    rw [OneFamilyRetainedSource.step_odd (by omega : value z u%2=1)] at h
    exact ⟨(3*value z u+1)/2,by omega,by omega,.inr (.inl (by omega)),eq.trans h⟩
  | fork l r ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    rw [rows] at paid
    obtain ⟨pl,pr⟩ := paid.split
    rcases (show u=0+2*(u/2) ∨ u=1+2*(u/2) by omega) with e|e
    · have eq : value x u=value (sub x 0 2) (u/2) := by rw [sub_value,←e]
      rw [eq] at pl ⊢
      exact ih a (u/2) pl
    have eq : value x u=value (sub x 1 2) (u/2) := by rw [sub_value,←e]
    rw [eq] at pr ⊢
    exact jh b (u/2) pr
  | thirds l c r ih jh kh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,d⟩ := Bool.and_eq_true_iff.mp a
    rw [rows] at paid
    obtain ⟨pl,q⟩ := paid.split
    obtain ⟨pc,pr⟩ := q.split
    rcases (show u=0+3*(u/3) ∨ u=1+3*(u/3) ∨ u=2+3*(u/3) by omega) with e|e|e
    · have eq : value x u=value (sub x 0 3) (u/3) := by rw [sub_value,←e]
      rw [eq] at pl ⊢
      exact ih a (u/3) pl
    · have eq : value x u=value (sub x 1 3) (u/3) := by rw [sub_value,←e]
      rw [eq] at pc ⊢
      exact jh d (u/3) pc
    have eq : value x u=value (sub x 2 3) (u/3) := by rw [sub_value,←e]
    rw [eq] at pr ⊢
    exact kh b (u/3) pr

theorem at_row (inv : Inv P) {tr : Tree} {d : ℕ} (ok : audit tr ⟨d,36⟩=true)
    (eq : n%36=d) (paid : Pays P n (rows tr ⟨d,36⟩)) : Descent P n := by
  have decomp : n=value ⟨d,36⟩ (n/36) := by rw [← eq]; exact (Nat.mod_add_div n 36).symm
  rw [decomp] at paid ⊢
  exact descend inv ok _ paid


#print axioms descend
#print axioms at_row
end CollatzConjecture.Row314RetainedCore
