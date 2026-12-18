import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
namespace CollatzConjecture.WalletEightDonorWalk
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

abbrev Agree (P : ℕ→Prop) (n : ℕ) := P n ↔ P (9*n-1)

structure Row where
  own : Form
  left : Form
  right : Form
  o1 : ℕ
  o2 : ℕ
  l1 : ℕ
  l2 : ℕ
  r1 : ℕ
  r2 : ℕ
def Valid (r : Row) : Prop :=
  0<r.own.constant ∧ 0<r.left.constant ∧ 0<r.right.constant ∧
  r.left.constant<r.own.constant ∧ r.right.constant<r.own.constant ∧
  r.left.slope≤r.own.slope ∧ r.right.slope≤r.own.slope ∧
  2^r.o1∣r.own.slope ∧ 2^r.o2∣(upper r.own).slope ∧ 2^r.l1∣r.left.slope ∧
  2^r.l2∣(upper r.left).slope ∧ 2^r.r1∣r.right.slope ∧ 2^r.r2∣(upper r.right).slope ∧
  endpoint r.own r.o1=endpoint r.left r.l1 ∧ endpoint (upper r.left) r.l2=endpoint r.right r.r1 ∧
  endpoint (upper r.right) r.r2=endpoint (upper r.own) r.o2
instance (r : Row) : Decidable (Valid r) := by unfold Valid;infer_instance
private theorem travel {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (k x : ℕ) : P x↔P (shortcutStep^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply];exact (inv x).trans (ih _)
private theorem port {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {f g : Form} {a b : ℕ}
    (pa : 2^a∣f.slope) (pb : 2^b∣g.slope) (h : endpoint f a=endpoint g b) (k : ℕ) :
    P (value f k) ↔ P (value g k) := by
  have eq := congrArg (fun x=>value x k) h
  rw [←endpoint_value _ _ _ pa,←endpoint_value _ _ _ pb] at eq
  exact (travel inv a _).trans (eq ▸ (travel inv b _).symm)
theorem wallet {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {r : Row} (ok : Valid r) (k : ℕ)
    (L : Agree P (value r.left k)) (R : Agree P (value r.right k)) :
    Agree P (value r.own k) := by
  obtain ⟨po,pl,pr,_,_,_,_,a,b,c,d,e,f,ab,cd,ef⟩ := ok
  have h1 := port inv a c ab k
  have h2 := port inv d e cd k
  have h3 := port inv f b ef k
  rw [upper_value _ _ pl] at h2
  rw [upper_value _ _ pr,upper_value _ _ po] at h3
  exact h1.trans (L.trans (h2.trans (R.trans h3)))
theorem prices {r : Row} (ok : Valid r) (k : ℕ) :
    0<value r.left k ∧ 0<value r.right k ∧ value r.left k<value r.own k ∧ value r.right k<value r.own k := by
  obtain ⟨_,a,b,c,d,e,f,_⟩ := ok
  unfold value
  exact ⟨by omega,by omega,Nat.add_lt_add_of_lt_of_le c (Nat.mul_le_mul_right _ e),Nat.add_lt_add_of_lt_of_le d (Nat.mul_le_mul_right _ f)⟩

def row18605458030989 : Row := ⟨⟨6343360874098968770866,62177039921456256909312⟩,⟨1543437862225936233778,15128635983451046019072⟩,⟨1626008612056953398578,15937986879685052596224⟩,25,25,61,61,69,69⟩
theorem valid_row18605458030989 : Valid row18605458030989 := by decide +kernel
#print axioms valid_row18605458030989

def row87235835395872 : Row := ⟨⟨47794720821736473377074,62177039921456256909312⟩,⟨11629195184526633579826,15128635983451046019072⟩,⟨12251333198513655129394,15937986879685052596224⟩,25,25,61,61,69,69⟩
theorem valid_row87235835395872 : Valid row87235835395872 := by decide +kernel
#print axioms valid_row87235835395872

def row155866212760755 : Row := ⟨⟨27069040847917721073970,62177039921456256909312⟩,⟨6586316523376284906802,15128635983451046019072⟩,⟨6938670905285304263986,15937986879685052596224⟩,25,25,61,61,69,69⟩
theorem valid_row155866212760755 : Valid row155866212760755 := by decide +kernel
#print axioms valid_row155866212760755

def row26990214881169 : Row := ⟨⟨1846322556657995699506,1943032497545508028416⟩,⟨898477698616672236850,945539748965690376192⟩,⟨946544406773119722802,996124179980315787264⟩,20,20,57,57,65,65⟩
theorem valid_row26990214881169 : Valid row26990214881169 := by decide +kernel
#print axioms valid_row26990214881169

def row95620592246052 : Row := ⟨⟨550967558294323680562,1943032497545508028416⟩,⟨268117865972878652722,945539748965690376192⟩,⟨282461620119575864626,996124179980315787264⟩,20,20,57,57,65,65⟩
theorem valid_row95620592246052 : Valid row95620592246052 := by decide +kernel
#print axioms valid_row95620592246052

def row164250969610935 : Row := ⟨⟨1198645057476159690034,1943032497545508028416⟩,⟨583297782294775444786,945539748965690376192⟩,⟨614503013446347793714,996124179980315787264⟩,20,20,57,57,65,65⟩
theorem valid_row164250969610935 : Valid row164250969610935 := by decide +kernel
#print axioms valid_row164250969610935

def row33683651469323 : Row := ⟨⟨11816238857465275234354,15544259980364064227328⟩,⟨3833431688908975486258,5042878661150348673024⟩,⟨4038512396546081170738,5312662293228350865408⟩,23,23,61,61,69,69⟩
theorem valid_row33683651469323 : Valid row33683651469323 := by decide +kernel
#print axioms valid_row33683651469323

def row202320091148631 : Row := ⟨⟨43264722218156746857010,124354079842912513818624⟩,⟨28071937130509836596530,80686058578405578768384⟩,⟨29573728005804601517362,85002596691653613846528⟩,26,26,65,65,73,73⟩
theorem valid_row202320091148631 : Valid row202320091148631 := by decide +kernel
#print axioms valid_row202320091148631
#print axioms wallet
#print axioms prices
end CollatzConjecture.WalletEightDonorWalk
