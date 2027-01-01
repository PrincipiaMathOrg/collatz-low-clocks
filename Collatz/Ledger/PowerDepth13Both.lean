import Collatz.Ledger.PowerDepth13ShieldBook
import Collatz.Ledger.PowerDepth13Reduction

/-!
# The joint buyer restriction and the price of its actual owner

At a remaining depth-13 address the stock price of the H5 owner is
exactly 2^65 times that owner's physical input. The larger terminal at
this address is strictly cheaper even at 2^53 times its physical input,
before the common tariff multiplier. No change of rank is assumed here.
-/
namespace CollatzConjecture.PowerDepth13Both
open PowerDepth13Mask (ownerA ownerB buyerA buyerB)
open PowerDepth13Frontier (On Left Off Original)
open PowerDepth13Single (rayA rayB Sound join)
open PowerDepth13Reduction (unit_drop)
open Row314ResidualBuyerRank (Source rank)
open Row314CommonRank (parent Guard Below)
open Row314CriticalOriginal (old L)
open Row314CommonSparse (cost Moved)
open Row314CriticalTransfer (Link Inv)
open Row314BatchRetainedShield (stock)
open Row314OwnerFloorDiscount (Floor)
open Row314NestedSiblingRule (Base)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314OwnOneFullGradeTable (grade)
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private live_of_guard from Collatz.Community.Ledger.Row314OwnTwoLift
set_option maxHeartbeats 24000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 8192
variable {h t b d : ℕ} {P : ℕ → Prop}

def areaA (n : ℕ) := PowerDepth13Payments.areaA n ∨ PowerDepth13ShieldBook.areaA n
def areaB (n : ℕ) := PowerDepth13Payments.areaB n ∨ PowerDepth13ShieldBook.areaB n
theorem paidA : Sound rayA areaA := join PowerDepth13Payments.paidA PowerDepth13ShieldBook.paidA
theorem paidB : Sound rayB areaB := join PowerDepth13Payments.paidB PowerDepth13ShieldBook.paidB

theorem owner_stock (gd : Guard h) (base : Base Extra h) (five : h%8=7)
    (high : ¬Floor (parent h)) : stock (parent h)=2^65*parent h := by
  classical
  have keep : Keep (parent h) := by
    rcases base.1 with ⟨even,_⟩|⟨_,k⟩
    · omega
    exact k
  have mid := ((Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp keep).resolve_left high
  have phase : parent h%2304=2098 := by unfold parent; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (parent h) := by
    have ns := base.2.1
    unfold Row314OwnThreeFourFive.Raised parent
    omega
  have eq : stock (parent h)=fee (parent h)*parent h :=
    ThreeRow314Price.at_open314 (live_of_guard gd) (by unfold parent; omega)
  rw [eq,fee,Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_not_one grade (by omega)]
  unfold Row314StratifiedPrice.price
  rw [ite_eq_left ⟨phase,nr⟩,ite_eq_right (not_not_intro keep),ite_eq_right high,ite_eq_left mid]
  rfl

theorem gap {S T : ℕ → Prop} (q : Left S T b) :
    ∃ h, Guard h ∧ Base Extra h ∧ h%8=7 ∧ PowerDepth13Frontier.Two S T (parent h) b ∧
      stock (parent h)=2^65*parent h ∧
      2^53*b<stock (parent h) ∧ stock (parent h)<2^58*b := by
  obtain ⟨j,gd,base,five,high,_,rows⟩:=q
  have actual:=owner_stock gd base five high
  refine ⟨j,gd,base,five,rows,actual,?_⟩
  rw [actual]
  rcases rows with ⟨n,eq,rfl,_⟩|⟨n,eq,rfl,_⟩
  · rw [eq];unfold buyerA ownerA;omega
  rw [eq];unfold buyerB ownerB;omega

theorem terminal (s : Source (2^13*t)) :
    ¬Shield (parent (2^13*t)) ∧ 2^128*parent (2^13*t) ≤ stock (parent (2^13*t)) := by
  have off : ¬Shield (parent (2^13*t)) := fun sh =>
    (PowerDirectForty.separated_iff.mpr s).2 (PowerDepth13Mask.on_shield sh)
  exact ⟨off,Row314OwnerFloorDiscount.unshielded_stock
    (Row314CostedPointed.only_height_one s.callback) off⟩

def Allowed (h : ℕ) := Off areaA areaB h
def Cleared (b : ℕ) := On areaA areaB b

theorem retain (s : Source h) : Allowed h :=
  PowerDepth13Frontier.cut paidA paidB s

theorem exceptions (s : Source (2^13*t)) :
    old (parent (2^13*t))=parent (2^13*t) ∧ Left areaA areaB (parent (2^13*t)) :=
  ⟨PowerDepth13Frontier.at_unit s,PowerDepth13Frontier.narrow paidA paidB s⟩

theorem original_price (hit : Cleared b) (inv : Inv P) : Below old P b → Q P b :=
  PowerDepth13Frontier.paid paidA paidB hit inv

theorem residual (hit : Cleared b) (inv : Inv P) : Below rank P b → Q P b :=
  PowerDepth13Frontier.at_rank paidA paidB hit inv

theorem sparse (hit : Cleared b) (inv : Inv P) : Below cost P b → Q P b :=
  PowerDepth13Frontier.sparse paidA paidB hit inv

theorem no_link (hit : Cleared b) : ¬Link cost d old b :=
  PowerDepth13Frontier.no_link paidA paidB hit

theorem match_at_depth (l : Link cost d old (parent (2^13*t))) :
    Left areaA areaB (parent (2^13*t)) ∧
    (d=parent (2^13*t) ∨ (Moved d ∧ 1917*(L*d)<1729*parent (2^13*t) ∧
      2^358*d<parent (2^13*t))) := by
  have src := PowerDirectMatch.exact_source.mpr l.flip.active
  obtain ⟨unit,left⟩ := exceptions src
  refine ⟨left,?_⟩
  rcases Row314CommonSparse.shifted l with ⟨eq,_⟩|⟨m,_⟩
  · exact .inl eq
  exact .inr ⟨m,unit_drop l unit m⟩

theorem original_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    Original areaA areaB ReachesOne :=
  PowerDepth13Frontier.original paidA paidB

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    PowerDirectMatch.Remaining Allowed :=
  PowerDepth13Frontier.transfer paidA paidB

#print axioms retain
#print axioms exceptions
#print axioms original_price
#print axioms residual
#print axioms sparse
#print axioms no_link
#print axioms paidA
#print axioms paidB
#print axioms owner_stock
#print axioms gap
#print axioms terminal
#print axioms match_at_depth
#print axioms original_iff
#print axioms open_steps_iff
end CollatzConjecture.PowerDepth13Both
