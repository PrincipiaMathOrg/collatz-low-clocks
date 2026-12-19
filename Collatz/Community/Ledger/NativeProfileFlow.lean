import Collatz.Community.Ledger.NativeUpperPathAPI
import Collatz.Community.Ledger.Row314BinarySeed
import Collatz.Community.Ledger.Row314FootCallerCheapCatalog

namespace CollatzConjecture.NativeProfileFlow
open ThreeHeightSixGateCertificates (Gate Form value)
open Row314FootInterior (Receipt)
open Row314JointInterior (PathData)
open Row314FootRank (Foot CompanionBook)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314StratifiedPrice (Floor)
set_option maxRecDepth 60000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 2048

def Eligible (b c : ℕ) : Prop :=
  Floor LowDonors c ∧ c%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised c ∧ c<2^30*b
def Ready (A S a s : ℕ) : Prop := ∀ z,Eligible (A+S*z) (a+s*z)
def ordinary (A S a s : ℕ) : Prop :=
  a%2304=2098 ∧ s%9437184=0 ∧ a%9437184≠6010930 ∧ a<2^30*A ∧ s≤2^30*S
instance (A S a s : ℕ) : Decidable (ordinary A S a s) := by unfold ordinary;infer_instance
variable {A S : ℕ}

theorem admitFloor {a s : ℕ} (ok : ordinary A S a s)
    (f : ∀ z, Floor LowDonors (a+s*z)) : Ready A S a s := by
  obtain ⟨five,step,nr,l,r⟩:=ok
  intro z
  have mul : (s*z)%9437184=0 := by rw [Nat.mul_mod,step];simp
  have lt : a+s*z<2^30*(A+S*z) := by
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right _ r)
  exact ⟨f z,by omega,by unfold Row314OwnThreeFourFive.Raised;omega,lt⟩

theorem interior {rs : List Receipt} (book : PathData rs) (i : ℕ) (hi : i<rs.length)
    (a s : ℕ) (ok : ordinary A S a s)
    (eq : a%rs[i].gate.form.slope=rs[i].gate.form.constant%rs[i].gate.form.slope ∧
        s%rs[i].gate.form.slope=0) : Ready A S a s := by
  apply admitFloor ok
  intro z
  refine .inl (.inr (.inl ⟨rs,book,rs[i],List.getElem_mem _,?_⟩))
  rw [Nat.add_mod,Nat.mul_mod,eq.2,eq.1];simp

theorem companion {gs : List Gate} (book : CompanionBook gs)
    (i : ℕ) (hi : i<gs.length) (a s : ℕ)
    (eq : a%gs[i].form.slope=gs[i].form.constant%gs[i].form.slope ∧ s%gs[i].form.slope=0)
    (z : ℕ) : Foot (a+s*z) := by
  refine ⟨gs,book,gs[i],List.getElem_mem _,?_⟩
  rw [Nat.add_mod,Nat.mul_mod,eq.2,eq.1];simp

theorem called {f : Form} {gs ts : List Gate} (pair : Row314FootCallerCheap.Paired f gs)
    (book : CompanionBook ts) (i j : ℕ) (hi : i<gs.length) (hj : j<ts.length)
    (u p a s : ℕ) (ok : ordinary A S a s)
    (eq : a=gs[i].form.constant+gs[i].form.slope*u ∧ s=gs[i].form.slope*p ∧
      (f.constant+f.slope*u)%ts[j].form.slope=ts[j].form.constant%ts[j].form.slope ∧
      (f.slope*p)%ts[j].form.slope=0) : Ready A S a s := by
  apply admitFloor ok
  intro z
  refine .inl (.inl ⟨f,gs,pair,gs[i],List.getElem_mem _,u+p*z,?_,?_⟩)
  · unfold value
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.add_assoc]
    exact companion book j hj _ _ eq.2.2 z
  · rw [eq.1,eq.2.1];unfold value;ring

theorem from127 {ts : List Gate} (book : CompanionBook ts)
    (i : ℕ) (hi : i<ts.length) (u p a s : ℕ) (ok : ordinary A S a s)
    (eq : a=36658+82944*u ∧ s=82944*p ∧
      (65170+147456*u)%ts[i].form.slope=ts[i].form.constant%ts[i].form.slope ∧
      (147456*p)%ts[i].form.slope=0) : Ready A S a s := by
  apply admitFloor ok
  intro z
  refine .inr (.inl ⟨u+p*z,?_,?_⟩)
  · change a+s*z=82+288*(127+288*(u+p*z))
    rw [eq.1,eq.2.1];ring
  · change Foot (82+288*(226+512*(u+p*z)))
    rw [show 82+288*(226+512*(u+p*z))=65170+147456*u+147456*p*z by ring]
    exact companion book i hi _ _ eq.2.2 z

def Supported (b : ℕ) : Prop := ∀ P : ℕ→Prop, (∀ n,P n↔P (shortcutStep n)) →
  (∀ c,Eligible b c→NativeUpperPathAPI.Q P c) → NativeUpperPathAPI.Q P b

open NativeUpperPathAPI (Wallet upper)
open Row314BinaryJoin (Result)
theorem assemble {fs : List NativeUpperPathAPI.Form} {b : NativeUpperPathAPI.Form} (pos : 0<b.a)
    (eligible : ∀ {f}, f∈fs → Ready b.a b.s f.a f.s)
    (graph : ∀ {P H : ℕ→Prop}, (∀ n,P n↔P (shortcutStep n)) → (∀ x,H x→Wallet fs.toArray P x) →
      Result H (fun z=>P (NativeUpperPathAPI.value b z)) (fun z=>P (NativeUpperPathAPI.value (upper b) z)) 0 1)
    (z : ℕ) : Supported (NativeUpperPathAPI.value b z) :=by
  intro P inv fund
  have wallet : ∀ x,x=z→Wallet fs.toArray P x :=by
    intro x eq
    subst x
    intro i
    have small : i.val<fs.length :=by simpa using i.isLt
    have member : fs[i.val]∈fs:=List.getElem_mem small
    have ready:=eligible member
    have ap : 0<fs[i.val].a :=by
      have one:=(ready 0).2.1
      simp only [Nat.mul_zero,Nat.add_zero] at one
      omega
    have paid : NativeUpperPathAPI.Q P (NativeUpperPathAPI.value fs[i.val] z) :=fund _ (ready z)
    change 0<fs.toArray[i.val].a ∧ NativeUpperPathAPI.Q P (NativeUpperPathAPI.value fs.toArray[i.val] z)
    simpa only [List.getElem_toArray] using And.intro ap paid
  have ans:=graph inv wallet z
  rw [Nat.one_mul,Nat.zero_add] at ans
  simpa only [NativeUpperPathAPI.Q,NativeUpperPathAPI.upper_value pos] using ans rfl
#print axioms assemble
#print axioms interior
#print axioms called
#print axioms from127
end CollatzConjecture.NativeProfileFlow
