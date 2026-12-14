import Collatz.Ledger.PowerDepth13Graph
import Collatz.Ledger.PowerDepth13OwnersKeep
import Collatz.Ledger.PowerDepth13Shield
import Collatz.Ledger.PowerDirectMatch

/-!
# Exact terminal and owner restrictions at depth 13

The path to an address congruent to 82 modulo 2359296 is primitive.
The owner check leaves only two possible tickets. Pull each one
through its actual edge to recover the simultaneous buyer progression.
-/
namespace CollatzConjecture.PowerDepth13Mask
open PowerDepth13OwnersKeep (In A B ownerRays)
open PowerDepth13Graph (rows sourceA sourceB endA endB)
open PowerDirectPullback (Flag At)
open ThreeHeightSixGateCertificates (Form value Avoids)
open Row314CommonRank (parent)
open Row314CompFiveLocate (pick_spec)
open Row314NestedSiblingRule (Base)
open Row314OwnerFloorDiscount (Floor)
open Row314TwoFamilyIndependentPointed (Keep)
open PowerThreadPair (Marked)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000

def proj (h : Flag) := ((value h.form h.residue)%(h.form.slope*h.period),h.form.slope*h.period)
def good (h : Flag) : Prop :=
  h.form.slope%2304=0 ∧ (h.form.constant%2304=2098 → proj h ∈ ownerRays) ∧
  (h.form=sourceA ∨ Avoids (proj h).1 (proj h).2 A.2 A.1) ∧
  (h.form=sourceB ∨ Avoids (proj h).1 (proj h).2 B.2 B.1)
instance (h : Flag) : Decidable (good h) := by unfold good; infer_instance
theorem checked : rows.all (fun h => decide (good h))=true := by decide +kernel

variable {p : Form} {u b h : ℕ}

theorem refine_owner (suspect : At rows p u) (side : value p u%2304=2098)
    (keep : Keep (value p u)) :
    ((p=sourceA ∧ In A (value p u)) ∨ (p=sourceB ∧ In B (value p u))) ∧
      ¬Floor (value p u) := by
  obtain ⟨f,mem,rfl,modulo⟩ := suspect
  obtain ⟨flat,list,ca,cb⟩ := of_decide_eq_true (List.all_eq_true.mp checked f mem)
  have small : f.form.constant%2304=2098 := by
    unfold value at side
    rw [Nat.add_mod,Nat.mul_mod,flat] at side
    simpa using side
  have tag : In (proj f) (value f.form u) := by
    have a := (modulo.mul_left' f.form.slope).add_left f.form.constant
    change value f.form u % (f.form.slope*f.period) =
      value f.form f.residue % (f.form.slope*f.period) % (f.form.slope*f.period)
    rw [Nat.mod_mod]
    exact a
  obtain ⟨left|right,low⟩ := PowerDepth13OwnersKeep.restrict ⟨proj f,list small,tag⟩ keep
  · exact ⟨.inl ⟨ca.resolve_right (fun no =>
        PowerDepth13OwnersKeep.incompatible no tag left),left⟩,low⟩
  exact ⟨.inr ⟨cb.resolve_right (fun no =>
        PowerDepth13OwnersKeep.incompatible no tag right),right⟩,low⟩

def ownerA (t : ℕ) := 113053134898+587068342272*t
def ownerB (t : ℕ) := 2818661570866+7044820107264*t
def buyerA (t : ℕ) := 329662941364306+1711891286065152*t
def buyerB (t : ℕ) := 577913705201746+1444408272617472*t

def Pair (x b : ℕ) := (∃ t, x=ownerA t ∧ b=buyerA t) ∨ (∃ t, x=ownerB t ∧ b=buyerB t)

theorem pairA (hit : In A (value sourceA u)) (dest : b=value endA u) :
    Pair (value sourceA u) b := by
  have e : (3780658+4478976*u)%587068342272=113053134898 := hit
  have t : ∃ n, u=25240+131072*n := ⟨u/131072,by omega⟩
  obtain ⟨n,rfl⟩ := t
  rw [dest]
  refine .inl ⟨n,?_,?_⟩ <;> simp only [value,sourceA,endA,ownerA,buyerA] <;> ring

theorem pairB (hit : In B (value sourceB u)) (dest : b=value endB u) :
    Pair (value sourceB u) b := by
  have e : (24058162+26873856*u)%7044820107264=2818661570866 := hit
  have t : ∃ n, u=104884+262144*n := ⟨u/262144,by omega⟩
  obtain ⟨n,rfl⟩ := t
  rw [dest]
  refine .inr ⟨n,?_,?_⟩ <;> simp only [value,sourceB,endB,ownerB,buyerB] <;> ring

theorem combine (suspect : At rows p u) (side : value p u%2304=2098)
    (keep : Keep (value p u)) (toA : p=sourceA → b=value endA u)
    (toB : p=sourceB → b=value endB u) :
    Pair (value p u) b ∧ ¬Floor (value p u) := by
  obtain ⟨⟨rfl,hit⟩|⟨rfl,hit⟩,low⟩ := refine_owner suspect side keep
  · exact ⟨pairA hit (toA rfl),low⟩
  exact ⟨pairB hit (toB rfl),low⟩

def Risk (b : ℕ) :=
  ∃ h, Row314CommonRank.Guard h ∧ Base Extra h ∧ h%8=7 ∧
    Pair (parent h) b ∧ ¬Floor (parent h)

theorem identify (address : b%2359296=82) (mark : Marked b) : Risk b := by
  obtain ⟨_,h,guard,res,five,⟨z,sel,used,_⟩,_⟩ := mark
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
  refine ⟨h,guard,res,five,?_⟩
  rw [←link] at keep ⊢
  exact combine suspect (by rw [physical];omega) keep a c

theorem geometry (r : Risk b) :
    b%4718592=2359378 ∧ (b%286654464=274858066 ∨ b%286654464=246546514) := by
  obtain ⟨_,_,_,_,⟨n,_,rfl⟩|⟨n,_,rfl⟩,_⟩ := r
  · unfold buyerA; omega
  unfold buyerB; omega

theorem even : PowerDepth14Paths.Clear := by
  intro t mark
  have bad := (geometry (identify (b:=PowerDepth14Paths.base t)
    (by unfold PowerDepth14Paths.base parent; omega) mark)).1
  unfold PowerDepth14Paths.base parent at bad
  omega

theorem odd : PowerDepth13Paths.Clear := by
  intro t coin mark
  have bad := (geometry (identify (b:=PowerDepth13Paths.base t)
    (by unfold PowerDepth13Paths.base parent; omega) mark)).2
  omega

theorem on_shield {t : ℕ} (sh : Row314TwoFamilyIndependentFootprints.Shield (parent (2^13*t))) :
    PowerThreadLine.Joined (parent (2^13*t)) := PowerDepth13Shield.joined even odd sh

theorem of_source {t : ℕ} (s : Row314ResidualBuyerRank.Source (2^13*t)) :
    Risk (parent (2^13*t)) := by
  rcases s.stalled with ⟨_,sh⟩|⟨m,_⟩
  · exact ((PowerDirectForty.separated_iff.mpr s).2 (on_shield sh)).elim
  exact identify (by unfold parent;omega) m

theorem no_even (t : ℕ) : ¬Row314ResidualBuyerRank.Source (2^14*t) := by
  intro s
  rw [show 2^14*t=2^13*(2*t) by ring] at s
  have bad := (geometry (of_source s)).1
  unfold parent at bad
  omega

#print axioms checked
#print axioms refine_owner
#print axioms pairA
#print axioms pairB
#print axioms combine
#print axioms identify
#print axioms geometry
#print axioms even
#print axioms odd
#print axioms on_shield
#print axioms of_source
#print axioms no_even
end CollatzConjecture.PowerDepth13Mask
