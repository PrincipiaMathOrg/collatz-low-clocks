import Collatz.Ledger.PowerTariffPaths

/-!
# Restoring the ordinary Shield price at selected discounted terminals

The construction works for any set X of physical terminal values. Its
two independent obligations are affordability at EVERY eligible H5
caller, and an actual path at each changed buyer. Merely restoring the
price need not preserve activity at the other inputs. The matching
theorem accounts explicitly for those displaced cases.
-/
namespace CollatzConjecture.PowerOwnerTariff
open Row314CommonRank (Guard parent Below)
open Row314CostedPointed (K terminal cap)
open Row314CriticalOriginal (old L lp)
open Row314CriticalTransfer (Valid Active Distinct Link)
open Row314BatchRetainedShield (stock)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314NestedSiblingRule (Base)
open PowerThreadPair (Marked)
open PowerTariffPaths (Funded)
open ThreeLowPairRank (Q)
open private tariff positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
open private Callback Extra purchases from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private oldPaid five from Collatz.Community.Ledger.Row314CostedPointed
open private ownOne_admissible from Collatz.Community.Ledger.Row314OwnTwoLift
open private oneLower from Collatz.Ledger.Row314BatchSiblingCircuits
set_option maxHeartbeats 48000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 8192

variable {X : ℕ → Prop} {h b c d : ℕ} {P : ℕ → Prop}

def Affordable (X : ℕ → Prop) : Prop :=
  ∀ h b, Guard h → Base Extra h → h%8=7 → terminal h b → X b →
    2^30*b < stock (parent h)

def Covered (X : ℕ → Prop) : Prop :=
  ∀ b, X b → Marked b → Funded b

def Changed (X : ℕ → Prop) (b : ℕ) : Prop := X b ∧ Marked b

noncomputable def weight (X : ℕ → Prop) (b : ℕ) : ℕ := by
  classical
  exact if Changed X b then L*b else old b

theorem raised (q : Changed X b) : weight X b=L*b := by
  unfold weight
  exact ite_eq_left q

theorem kept (q : ¬Changed X b) : weight X b=old b := by
  unfold weight
  exact ite_eq_right q

theorem unit (m : Marked b) : old b=b := by
  classical
  exact Row314CostlyTerminalLift.at_discount m

theorem unchanged (m : ¬Marked b) : weight X b=K*stock b := by
  classical
  rw [kept (fun q => m q.2)]
  exact Row314CostlyTerminalLift.at_retained m

theorem monotone (X : ℕ → Prop) (c : ℕ) : old c ≤ weight X c := by
  by_cases q : Changed X c
  · rw [raised q,unit q.2]
    exact Nat.le_mul_of_pos_left _ lp
  exact (kept q).ge

theorem ceiling (X : ℕ → Prop) (c : ℕ) : weight X c ≤ K*stock c := by
  by_cases q : Changed X c
  · rw [raised q,L,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (oneLower c q.2.1.1)
  rw [kept q]
  exact Row314BatchMixedPrice.ceiling Extra _

theorem lower (off : ¬Marked b) (below : Below (weight X) P b) : Below stock P b := by
  intro c cp ca lt
  apply below c cp ca
  rw [unchanged off]
  exact (ceiling X c).trans_lt (Nat.mul_lt_mul_of_pos_left lt (Nat.succ_pos _))

theorem valid_mark (m : Marked c) : Valid c := by
  have a:=m.1.1
  unfold Valid
  omega

theorem owner_price (a : Affordable X)
    (gd : Guard h) (res : Base Extra h) (branch : h%8=7)
    (edge : terminal h c) (mark : Marked c) (le : c≤cap*parent h) :
    weight X c < K*stock (parent h) := by
  by_cases chosen : X c
  · rw [raised ⟨chosen,mark⟩,L,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (a h c gd res branch edge chosen) (Nat.succ_pos _)
  rw [kept (fun q => chosen q.1),unit mark]
  have big : parent h ≤ stock (parent h) := by
    have live : ThreeRow224Price.Live (parent h) :=
      ⟨.inr (.inr ⟨h,rfl,gd⟩),.inr (by unfold parent;omega)⟩
    have val : stock (parent h)=fee (parent h)*parent h :=
      ThreeRow314Price.at_open314 live (by unfold parent;omega)
    rw [val]
    exact Nat.le_mul_of_pos_left _ (positive _)
  exact le.trans_lt ((Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self cap)
    (show 0<parent h by unfold parent;omega)).trans_le (Nat.mul_le_mul_left K big))

theorem callback (a : Affordable X) (act : Active (weight X) b) :
    ∃ h, b=parent h ∧ Guard h ∧ Callback h := by
  classical
  by_cases marked : Marked b
  · obtain ⟨h,eq,gd⟩:=ownOne_admissible b marked.1
    exact ⟨h,eq,gd,.inr (eq ▸ marked)⟩
  obtain ⟨⟨pb,ab⟩,P,inv,below,bad⟩:=act
  have low:=lower marked below
  obtain ⟨h,rfl,gd⟩:=Row314LocalPayment.guarded_step inv
    ((positive 0).trans_le (tariff.bounded 0)) tariff.bounded pb ab low bad
  refine ⟨h,rfl,gd,?_⟩
  by_cases res : Base Extra h
  · rcases Row314CostedPointed.classify gd res with one|branch
    · exact .inl ⟨res,one⟩
    exfalso
    apply bad
    apply five inv branch
    intro c edge own size
    by_cases small : stock c < stock (parent h)
    · have x:=own.1
      exact low c (by omega) (by omega) small
    have m : Marked c := ⟨own,h,gd,res,branch,edge,le_of_not_gt small⟩
    have v := valid_mark m
    apply below c v.1 v.2
    rw [unchanged marked]
    exact owner_price a gd res branch edge m size
  exact (bad (oldPaid inv tariff (purchases inv) gd res low)).elim

theorem class_price (a : Affordable X) (act : Active (weight X) b) :
    Row314CriticalOriginal.Two (weight X) b := by
  obtain ⟨h,rfl,_,cb⟩:=callback a act
  have one := (Row314CostedPointed.only_height_one cb).1
  refine ⟨one,?_⟩
  by_cases changed : Changed X (parent h)
  · exact .inr (raised changed)
  rw [kept changed]
  by_cases m : Marked (parent h)
  · exact .inl (unit m)
  have sh : Shield (parent h) := by
    rcases (cb.resolve_right m).1.1 with ⟨_,held⟩|⟨five,_⟩
    · exact held
    unfold parent at one
    omega
  exact .inr (Row314CriticalOriginal.at_shield one sh m)

theorem distinct (a : Affordable X) : Distinct (weight X) :=
  Row314CriticalOriginal.distinct (fun _ => class_price a)

theorem paid (cov : Covered X) (q : Changed X b)
    (inv : Row314CriticalTransfer.Inv P) : Below (weight X) P b → Q P b :=
  cov b q.1 q.2 _ (ceiling X) (raised q).ge P inv

theorem off (cov : Covered X) (act : Active (weight X) b) : ¬Changed X b := by
  obtain ⟨_,P,inv,l,bad⟩:=act
  exact fun q => bad (paid cov q inv l)

#print axioms ceiling
#print axioms owner_price
#print axioms callback
#print axioms class_price
#print axioms distinct
#print axioms paid
#print axioms off
end CollatzConjecture.PowerOwnerTariff
