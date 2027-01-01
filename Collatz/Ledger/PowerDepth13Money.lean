import Collatz.Ledger.PowerOwnerTariff

/-!
# The depth-13 terminal change is affordable at every physical owner

The theorem uses the actual argument h and terminal edge, avoiding
a choice of a different owner that happens to share the same terminal.
-/
namespace CollatzConjecture.PowerDepth13Money
open PowerOwnerTariff (Affordable Changed)
open PowerDepth13Mask (Pair ownerA ownerB buyerA buyerB combine)
open ThreeHeightSixGateCertificates (value)
open Row314CommonRank (Guard parent)
open Row314CompFiveLocate (pick_spec)
open Row314NestedSiblingRule (Base)
open Row314OwnerFloorDiscount (Floor)
open Row314TwoFamilyIndependentPointed (Keep)
open Row314CostedPointed (terminal)
open Row314BatchRetainedShield (stock)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 60000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 4096

def Slice (b : ℕ) := b%2359296=82

theorem at_parent {h : ℕ} : Slice (parent h) ↔ 2^13 ∣ h := by
  unfold Slice parent
  omega

theorem physical {h b : ℕ} (_guard : Guard h) (res : Base Extra h) (five : h%8=7)
    (term : terminal h b) (address : Slice b) :
    Pair (parent h) b ∧ ¬Floor (parent h) := by
  obtain ⟨z,sel,used,_⟩:=term
  obtain ⟨w,picked,idx,physical,_⟩ := pick_spec (h/8)
  have same : z=w := Option.some.inj (sel.symm.trans picked)
  subst z
  have link : value w.claim.form w.parameter=parent h :=
    physical.trans (Row314OwnTwoLift.compFive_parent five).symm
  have keep : Keep (parent h) := by
    rcases res.1 with ⟨even,_⟩|⟨_,k⟩
    · omega
    exact k
  obtain ⟨suspect,a,c⟩ := PowerDepth13Graph.trace PowerDepth13Graph.safe address used idx
  rw [←link] at keep ⊢
  exact combine suspect (by rw [physical];omega) keep a c

theorem margin {h b : ℕ} (gd : Guard h) (base : Base Extra h) (five : h%8=7)
    (term : terminal h b) (hit : Slice b) :
    2^53*b<stock (parent h) ∧ stock (parent h)<2^58*b := by
  obtain ⟨rows,high⟩:=physical gd base five term hit
  rw [PowerDepth13Both.owner_stock gd base five high]
  rcases rows with ⟨n,eq,rfl⟩|⟨n,eq,rfl⟩
  · rw [eq];unfold buyerA ownerA;omega
  rw [eq];unfold buyerB ownerB;omega

theorem affordable : Affordable Slice := by
  intro h b gd base five term hit
  exact (Nat.mul_le_mul_right b (by decide : (2:ℕ)^30≤2^53)).trans_lt
    (margin gd base five term hit).1

theorem bounds {b : ℕ} (q : Changed Slice b) :
    (∃ n, b=buyerA n) ∨ (∃ n, b=buyerB n) := by
  obtain ⟨hit,_,h,gd,base,five,edge,_⟩:=q
  rcases (physical gd base five edge hit).1 with ⟨n,_,e⟩|⟨n,_,e⟩
  · exact .inl ⟨n,e⟩
  exact .inr ⟨n,e⟩

#print axioms at_parent
#print axioms physical
#print axioms margin
#print axioms affordable
#print axioms bounds
end CollatzConjecture.PowerDepth13Money
