import Collatz.Community.Ledger.Lower16OwnerOldPaid
namespace CollatzConjecture.Lower16OwnerCrossed
open Lower16OwnerOldPaid (Cell d z)
open Lower16SiblingPrice (O stock)
open Row314CommonRank (parent Guard)
open Row314SmallerTransfers (Meets)
open Original54HeightOneBook (pair)
open private lift from Collatz.Community.Ledger.Original54HeightOneBook
def Swap (W : ℕ→ℕ) (h : ℕ) := ∃ c,0<c ∧ c%9=1 ∧ W c<W (parent h) ∧
  Meets (parent h) (9*c-1) ∧ Meets (9*parent h-1) c
def good (v : Cell) : Prop :=
  0<v.a ∧ v.a%9=1 ∧ v.s%9=0 ∧
  v.rate*v.a<2^65*O v.r ∧ v.rate*v.s≤2^65*(3522410053632*v.p) ∧
  pair v.i v.j (O v.r) (9*v.a-1) (3522410053632*v.p) (9*v.s) ∧
  pair v.i v.j (9*O v.r-1) v.a (9*(3522410053632*v.p)) v.s
instance (v : Cell) : Decidable (good v) :=by unfold good;infer_instance

theorem funded {L h : ℕ} (v : Cell) (ok : good v) (t : ℕ)
    (owner : parent h=O (z v t)) (guard : Guard h)
    (supply : stock L (d v t)≤v.rate*d v t) : Swap (stock L) h :=by
  obtain ⟨ap,unit,mul,l,s,lo,hi⟩:=ok
  have shape : O (z v t)=O v.r+(3522410053632*v.p)*t :=by unfold O z;ring
  have six (a b : ℕ) (pos : 0<a) : 9*(a+b*t)-1=(9*a-1)+(9*b)*t :=by
    rw [Nat.mul_add,←Nat.mul_assoc];omega
  refine ⟨d v t,by unfold d;omega,?_,?_,?_,?_⟩
  · unfold d;rw [Nat.add_mod,Nat.mul_mod,mul,unit];simp
  · rw [Lower16ThirdCost.owner_exact owner guard]
    apply supply.trans_lt
    rw [shape];unfold d
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right _ s)
  · refine ⟨v.i,v.j,?_⟩
    rw [owner,shape];unfold d;rw [six _ _ ap];exact lift lo t
  · refine ⟨v.i,v.j,?_⟩
    rw [owner,shape,six _ _ (by unfold O;omega)]
    exact lift hi t
def Purchases (v : Cell) : Prop := ∀ {L h : ℕ} (t : ℕ), parent h=O (z v t) → Guard h → Swap (stock L) h
theorem buy (v : Cell) (ok : good v) (bill : ∀ (L t : ℕ),stock L (d v t)≤v.rate*d v t) : Purchases v :=
  fun t owner guard=>funded v ok t owner guard (bill _ t)
#print axioms buy
end CollatzConjecture.Lower16OwnerCrossed
