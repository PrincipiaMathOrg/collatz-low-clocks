import Collatz.Community.Ledger.Lower16ThirdCost
import Collatz.Community.Ledger.Original54CrossedRank
namespace CollatzConjecture.Lower16OwnerOldPaid
open Lower16SiblingPrice (O stock fee)
open Row314CommonRank (parent Paid Guard)
open Row314SmallerTransfers (Meets)
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
open private own1_live from Collatz.Community.Ledger.Lower16SiblingPrice
open Row314TwoFamilyIndependentFootprints (Shield CheapSix Donors)
open Row314OwnOneFullGradeTable (grade)
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)
set_option exponentiation.threshold 2048
set_option maxRecDepth 40000
set_option maxHeartbeats 10000000

structure Cell where
  r : ℕ
  p : ℕ
  a : ℕ
  s : ℕ
  i : ℕ
  j : ℕ
  rate : ℕ

def z (v : Cell) (t : ℕ):=v.r+v.p*t
def d (v : Cell) (t : ℕ):=v.a+v.s*t
def good (v : Cell) : Prop :=
  0<v.a ∧ v.a%9=1 ∧ v.s%9=0 ∧
  v.rate*v.a<2^65*O v.r ∧ v.rate*v.s≤2^65*(3522410053632*v.p) ∧
  pair v.i v.j (O v.r) v.a (3522410053632*v.p) v.s ∧
  pair v.i v.j (9*O v.r-1) (9*v.a-1) (9*(3522410053632*v.p)) (9*v.s)
instance (v : Cell) : Decidable (good v) :=by unfold good;infer_instance

theorem floor_stock {L c : ℕ} (five : c%2304=2098) (nr : ¬Row314OwnThreeFourFive.Raised c)
    (fl : Floor LowDonors c) : stock L c=c :=by
  have keep:=(Row314TwoFamilyIndependentFootprints.protected_five_iff c).mpr (.inl fl)
  have unit : fee c=1 :=by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade c=1
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_not_one grade (by omega)]
    exact Row314StratifiedPrice.at_floor grade five nr keep fl
  have eq : c=2098+2304*(c/2304) :=by omega
  have live : ThreeRow224Price.Live c :=by rw [eq];exact Original54CrossedRank.h2live _
  change ThreeRow314Price.weight L fee _ c=c
  rw [ThreeRow314Price.at_open314 live (by omega),unit,Nat.one_mul]

theorem shield_stock {L c : ℕ} (one : c%576=82) (sh : Shield c) : stock L c=2^30*c :=by
  have eq : c=parent (2*(c/576)) :=by unfold parent;omega
  have live : ThreeRow224Price.Live c :=by rw [eq];exact own1_live (by omega)
  have rate : fee c=2^30 :=by
    change Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade c=_
    rw [Row314TwoFamilyPrice.off_six grade (by omega),Row314FlexiblePrice.at_low grade one sh];rfl
  rw [show stock L c=fee c*c from ThreeRow314Price.at_open314 live (by omega),rate]

theorem funded {L h : ℕ} (v : Cell) (ok : good v) (t : ℕ)
    (owner : parent h=O (z v t)) (guard : Guard h)
    (supply : stock L (d v t)≤v.rate*d v t) : Paid (stock L) h :=by
  obtain ⟨ap,unit,mul,l,s,lo,hi⟩:=ok
  have shape : O (z v t)=O v.r+(3522410053632*v.p)*t :=by unfold O z;ring
  have six (a b : ℕ) (pos : 0<a) : 9*(a+b*t)-1=(9*a-1)+(9*b)*t :=by
    rw [Nat.mul_add,←Nat.mul_assoc];omega
  refine .inr (.inr (.inl ⟨d v t,by unfold d;omega,?_,?_,?_,?_⟩))
  · unfold d;rw [Nat.add_mod,Nat.mul_mod,mul,unit];simp
  · rw [Lower16ThirdCost.owner_exact owner guard]
    apply supply.trans_lt
    rw [shape];unfold d
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right _ s)
  · refine ⟨v.i,v.j,?_⟩
    rw [owner,shape];exact lift lo t
  · refine ⟨v.i,v.j,?_⟩
    rw [owner,shape,six _ _ (by unfold O;omega)]
    unfold d;rw [six _ _ ap];exact lift hi t
def Purchases (v : Cell) : Prop := ∀ {L h : ℕ} (t : ℕ), parent h=O (z v t) → Guard h → Paid (stock L) h
theorem buy (v : Cell) (ok : good v) (bill : ∀ (L t : ℕ),stock L (d v t)≤v.rate*d v t) : Purchases v :=
  fun t owner guard=>funded v ok t owner guard (bill _ t)
theorem floor_bill {A S a s : ℕ} (stocked : NativeProfileFlow.Ready A S a s) (L t : ℕ) :
    stock L (a+s*t)=a+s*t :=by
  obtain ⟨fl,one,nr,_⟩:=stocked t
  exact floor_stock one nr fl
#print axioms buy
#print axioms funded
#print axioms floor_stock
#print axioms shield_stock
end CollatzConjecture.Lower16OwnerOldPaid
