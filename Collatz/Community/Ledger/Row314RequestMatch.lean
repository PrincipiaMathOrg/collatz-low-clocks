import Collatz.Community.Ledger.Row314SixthAudit
import Collatz.Community.Ledger.Row314SixthOrigin
import Collatz.Community.Ledger.Row314RequestedExchange
import Collatz.Community.Ledger.Row314SparseIntersection
import Collatz.Community.Ledger.Row314SparseForward

namespace CollatzConjecture.Row314RequestMatch

open Row314CommonRank (parent Below)
open Row314CriticalOriginal (old L)
open Row314CriticalTransfer (Valid Inv Active Same)
open Row314CostedPointed (K)
open Row314PromotionPaths (Family)
open Row314SixthAudit (Source)
open Row314RequestedPromotion (weight Buyer Demand Discounted Shield stock)
open Row314RequestedExchange (Match)
open Row314SparseIntersection (Member Block)
open Row314SparseForward (Four Pivot)
open TriplingMersenneSupport (S)
open ThreeRow224Closed (scale)
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
set_option maxRecDepth 50000
set_option maxHeartbeats 35000000
set_option exponentiation.threshold 8192

/-- The two classes are indexed separately. No disjointness or
positive count of unsolved old buyers is assumed. -/
def Removed (b : ℕ) := Family b ∨ Row314SixthRequests.Family b

theorem earlier {b} (hit : Removed b) : old b=L*b := by
  rcases hit with firstClass|secondClass
  · exact Row314PromotionFamilies.original firstClass
  obtain ⟨one,held⟩ := Row314SixthOrigin.earlier secondClass
  apply Row314CriticalOriginal.at_shield one held
  rintro ⟨_,h,_,_,_,terminal,_⟩
  exact Row314SixthAudit.unmarked secondClass h terminal

theorem price {b} (hit : Family b) : weight b=K*(2^128*b) := by
  classical
  have mark := Row314RequestedPaths.retained hit
  have nd := Row314RequestedPromotion.not_terminal (Row314PromotionFamilies.unmarked hit)
  have eq : weight b=K*stock scale b := Row314CostlyTerminalLift.at_retained nd
  have one := mark.one
  have live : Live b := by
    obtain ⟨h,rfl,ev⟩ : ∃ h,b=parent h ∧ h%2=0 := ⟨b/288,by unfold parent; omega,by omega⟩
    exact Row314OwnOneTwinVariableClock.own1_live ev
  rw [eq,Row314RequestedPromotion.active live (by omega),Row314RequestedPromotion.at_buyer mark]

theorem partner {y} (act : Active weight y) : ∃ j, y=parent j ∧ Source j := by
  obtain ⟨j,rfl,g,cb,paid,seed⟩ := Row314RequestedExchange.critical act
  exact ⟨j,rfl,g,cb,paid,seed,Row314RequestedPaths.outside cb,Row314SixthAudit.outside cb⟩

theorem clear {j} (src : Source j) : ¬Removed (parent j) := by
  obtain ⟨_,_,_,_,x,y⟩ := src
  exact fun z => z.elim x y

structure Compatible (b y : ℕ) : Prop where
  low : old b≤old y
  high : weight y≤weight b
  moved : b≠y → Buyer b ∨ ¬Demand b ∨ old b=b ∨
    (Discounted y ∧ weight y=y ∧ y<old b ∧ old b≤old y)
  fresh : Removed b → ((Discounted y ∧ weight y=y) ∨
    (Shield y ∧ Demand y ∧ b<y ∧ weight y=L*y))
  changed : Family b → L*b≤old y ∧
    ((Discounted y ∧ weight y=y ∧ y<K*(2^128*b)) ∨
     (Shield y ∧ b<y ∧ y<2^98*b))
  transport :
    (Same old b weight y b y ∧ Same old b weight y (9*b-1) (9*y-1)) ∨
    (Same old b weight y b (9*y-1) ∧ Same old b weight y (9*b-1) y)

theorem compatibility {b y} (pair : Match b y) : Compatible b y := by
  obtain ⟨j,rfl,src⟩ := partner pair.flip.active
  have ne (hit : Removed b) : b≠parent j := fun eq => clear src (eq ▸ hit)
  refine ⟨pair.first_cost,pair.flip.first_cost,Row314RequestedExchange.displaced pair,?_,?_,pair.matchArms⟩
  · exact fun hit => Row314RequestedExchange.upward pair (earlier hit) (ne hit)
  exact fun hit => Row314RequestedExchange.window pair (earlier (.inl hit)) (price hit) (ne (.inl hit))

/-- Necessary arithmetic conditions at the very same paper request and
the same minimum, with the physical sparse cost. -/
def Incident (b y c m : ℕ) : Prop :=
  ∃ r ∈ TriplingMersenneSupport.paperRequests, ∃ t,
    TriplingOneFamilySparseRequests.source r t=m ∧
    let d := TriplingOneFamilySparseRequests.parent r t
    S d ∧ old b≤old d ∧ weight y≤weight d ∧ c≤d ∧ d<196609*m

structure Candidate (b y c m : ℕ) : Prop where
  pair : Compatible b y
  sparse : S c
  large : 1 < m
  row : m%4=3 ∧ m%3≠2 ∧ m%9≠4
  size : m≤4*b-1 ∧ m≤4*y-1 ∧ m≤4*c-1 ∧ c<196609*m ∧ old b≤old c ∧ weight y≤weight c
  request : Incident b y c m

abbrev Label (b y c m : ℕ) := Member old b weight y c m

variable {b y c m : ℕ}

theorem candidate (x : Block old b weight y c m) : Candidate b y c m := by
  refine ⟨compatibility x.old,x.sparse.1,x.cut.large,Row314JointCut.position x.cut,x.bounds,?_⟩
  obtain ⟨r,mem,t,src,sp,_,l,h,lo,hi⟩ := x.request
  exact ⟨r,mem,t,src,sp,l,h,lo,hi⟩

theorem obstruction (a : Active old b) : ∃ j c m u, Source j ∧
    Candidate b (parent j) c m ∧ Block old b weight (parent j) c m ∧
    Pivot (Label b (parent j) c m) u := by
  obtain ⟨y,pair,_⟩ := Row314RequestedExchange.unique_partner a
  obtain ⟨j,rfl,src⟩ := partner pair.flip.active
  obtain ⟨c,m,x⟩ := Row314SparseIntersection.exists_block pair
  obtain ⟨u,pu⟩ := Row314SparseForward.minimum x.budgets.1 x.sparse.1 x.cut.second
  exact ⟨j,c,m,u,src,candidate x,x,pu⟩

/-- The target can be a comparison on the first disagreeing tower,
with every smaller Four argument and all three strict budgets available. -/
theorem pay {P : ℕ → Prop} (inv : Inv P) (valid : Valid b)
    (close : ∀ j c m u, Source j → Candidate b (parent j) c m →
      Block old b weight (parent j) c m → Pivot (Label b (parent j) c m) u →
      Four (Label b (parent j) c m) u)
    (below : Below old P b) : Q P b := by
  by_contra bad
  obtain ⟨j,c,m,u,s,i,x,p⟩ := obstruction (b:=b) ⟨valid,P,inv,below,bad⟩
  exact p.apart (close j c m u s i x p)

#print axioms earlier
#print axioms price
#print axioms compatibility
#print axioms candidate
#print axioms obstruction
#print axioms pay
end CollatzConjecture.Row314RequestMatch
