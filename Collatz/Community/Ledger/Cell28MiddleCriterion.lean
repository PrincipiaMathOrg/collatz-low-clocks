import Collatz.Community.Ledger.Cell28MiddleRows
import Collatz.Community.Ledger.Cell28CrossRays
import Collatz.Community.Ledger.Cell28LoopRays
namespace CollatzConjecture.Cell28MiddleCriterion
open Row314TariffBottom (parent Goal)
open Row314MiddleFootprints (weight Explicit)
open Cell28MiddleRows (Registered)
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

private theorem ticket (L w : ℕ) : weight L (Cell28LoopPivot.helper w)=Cell28LoopPivot.helper w := by
  apply Cell28MiddleRows.unit
  · unfold Cell28LoopPivot.helper;omega
  · unfold Row314OwnThreeFourFive.Raised Cell28LoopPivot.helper;omega
  apply Or.inr
  apply Or.inl
  apply Cell28MiddleRows.in_ticket (1 : Fin 29)
  change (571723570+301989888*w)%301989888=571723570%301989888
  omega

theorem crossed (L t j : ℕ) (ray : Cell28CrossRays.onRay t j) {P : ℕ→Prop}
    (inv : ∀ n,P n↔P (shortcutStep n)) (below : TriplingAgreementBelowWith (weight L) P (TwoHelperCatalog.B 4 t)) :
    TwoHelperRankReplay.Q P (TwoHelperCatalog.B 4 t) := by
  obtain ⟨m,w,x,p⟩:=ray
  unfold Cell28CrossRays.spacing at x
  unfold Cell28CrossRays.scale at p
  rw [Nat.mul_assoc] at x p
  apply Cell28CrossLoop.purchase inv t j m w x p _ below
  have fee : weight L (Cell28CrossLoop.helper w)=Cell28CrossLoop.helper w := ticket L w
  rw [fee,Cell28MiddleRows.buyer_unit]
  exact (Cell28CrossLoop.geometry t j m w x p).2.2.2.2.2

theorem ordinary_paid (L k t j : ℕ) (ray : Cell28LoopRays.onRay t j) (eq : parent k=TwoHelperCatalog.B 4 t) :
    Row314CommonRank.Paid (weight L) k := by
  obtain ⟨m,w,x,p⟩:=ray
  unfold Cell28LoopRays.spacing at x
  unfold Cell28LoopRays.scale at p
  rw [Nat.mul_assoc] at x p
  obtain ⟨pos,unit,_,_,_,small⟩:=Cell28LoopPivot.geometry t j m w x p
  obtain ⟨lo,hi⟩:=Cell28LoopPivot.contacts t j m w x p
  have pe : Row314CommonRank.parent k=TwoHelperCatalog.B 4 t := eq
  refine Or.inr (Or.inr (Or.inl ⟨Cell28LoopPivot.helper w,pos,unit,?_,?_,?_⟩))
  · rw [pe,ticket,Cell28MiddleRows.buyer_unit];exact small
  · rw [pe];exact ⟨60+2*j,0,lo⟩
  · rw [pe];exact ⟨60+2*j,0,hi⟩

def Cut (h : ℕ) : Prop :=
  (∃ (r : Cell28FloorTable.Row) (v : ℕ),Cell28FloorTable.Accept r ∧ Registered r ∧
    r.ordinary=false ∧ parent h=Cell28FloorTable.buyer r v) ∨
  (∃ t j,Cell28CrossRays.onRay t j ∧ parent h=TwoHelperCatalog.B 4 t)

def Reduced (L : ℕ) (P : ℕ→Prop) : Prop :=
  ∀ h,Explicit h → ¬Row314CommonRank.Paid (weight L) h → ¬Cut h → Goal (weight L) P h

theorem remaining {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFootprints.Remaining L P ↔ Reduced L P := by
  constructor
  · intro before h e un _;exact before h e.1 e.2.1 e.2.2.1 un e.2.2.2
  intro after h tight sp six un check
  by_cases named : Cut h
  · rcases named with ⟨r,v,ok,reg,_,eq⟩ | ⟨t,j,ray,eq⟩
    · unfold Goal;rw [eq];exact Cell28MiddleRows.buy L r ok reg v inv
    · unfold Goal;rw [eq];exact crossed L t j ray inv
  exact after h ⟨tight,sp,six,check⟩ un named

open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
theorem open_steps {L : ℕ} (large : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Reduced L ReachesOne :=
  (Row314MiddleFootprints.open_steps_iff_remaining large).trans (remaining invariant L)

#print axioms crossed
#print axioms ordinary_paid
#print axioms remaining
#print axioms open_steps
end CollatzConjecture.Cell28MiddleCriterion
