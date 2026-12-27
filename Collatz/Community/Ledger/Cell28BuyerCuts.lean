import Collatz.Community.Ledger.Cell28MiddleCriterion
namespace CollatzConjecture.Cell28BuyerCuts
open Row314TariffBottom (parent Goal)
open Row314LocalizedFootprints (LowDonors)
open Cell28FloorTable (buyer helper)
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

/-- Promotion affects middle fees only. A low donor remains at its exact old price. -/
theorem same (allowed : ℕ→Prop) (L n : ℕ) (floor : LowDonors n) :
    Row314MiddleRaise.weight allowed L n=Row314MiddleFootprints.weight L n :=
  (Row314MiddleRaise.weight_eq (E:=allowed) (fun h=>h.2.2.2.1 (Or.inl floor)) L).trans
    (Row314MiddleRaise.weight_eq (E:=Row314MiddleFootprints.Allowed) (fun h=>h.2.2.2.1 (Or.inl floor)) L).symm

theorem buyer_fee (allowed : ℕ→Prop) (L t : ℕ) :
    Row314MiddleRaise.weight allowed L (TwoHelperCatalog.B 4 t)=TwoHelperCatalog.B 4 t :=
  (same allowed L _ (Or.inl (Cell28InteriorPrice.to_called (Cell28InteriorPrice.reverse_edge t)))).trans
    (Cell28MiddleRows.buyer_unit L t)

theorem prices (allowed : ℕ→Prop) (L : ℕ) (r : Cell28FloorTable.Row) (ok : Cell28FloorTable.Accept r)
    (reg : Cell28MiddleRows.Registered r) (v : ℕ) :
    Row314MiddleRaise.weight allowed L (helper r v)=helper r v ∧
    Row314MiddleRaise.weight allowed L (buyer r v)=buyer r v ∧
    Row314MiddleRaise.weight allowed L (helper r v)<Row314MiddleRaise.weight allowed L (buyer r v) := by
  obtain ⟨old,_,_⟩:=Cell28MiddleRows.prices L r ok reg v
  obtain ⟨i,g,s⟩:=reg
  obtain ⟨_,_,_,hit,sm⟩:=Cell28FloorTable.geometry r ok v
  rw [s,g] at hit
  have donor:=(same allowed L _ (Or.inr (Or.inl (Cell28MiddleRows.in_ticket i _ hit)))).trans old
  have caller : Row314MiddleRaise.weight allowed L (buyer r v)=buyer r v:=buyer_fee allowed L _
  exact ⟨donor,caller,by rw [donor,caller];omega⟩

theorem tube_fee (allowed : ℕ→Prop) (L w : ℕ) :
    Row314MiddleRaise.weight allowed L (Cell28CrossLoop.helper w)=Cell28CrossLoop.helper w := by
  let n:=Cell28CrossLoop.helper w
  have hit : n%301989888=571723570%301989888 := by dsimp [n,Cell28CrossLoop.helper];omega
  have low : LowDonors n:=Or.inr (Or.inl (Cell28MiddleRows.in_ticket (1 : Fin 29) n hit))
  have five : n%2304=2098 := by dsimp [n,Cell28CrossLoop.helper];omega
  have good : ¬Row314OwnThreeFourFive.Raised n := by dsimp [n,Cell28CrossLoop.helper,Row314OwnThreeFourFive.Raised];omega
  exact (same allowed L n low).trans (Cell28MiddleRows.unit L n five good low)

theorem any_promotion (allowed : ℕ→Prop) (L h : ℕ) (cut : Cell28MiddleCriterion.Cut h)
    {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) : Goal (Row314MiddleRaise.weight allowed L) P h := by
  rcases cut with ⟨r,v,ok,reg,_,eq⟩|⟨t,j,ray,eq⟩
  · unfold Goal
    rw [eq]
    exact Cell28FloorTable.buy r ok v inv (prices allowed L r ok reg v).2.2
  obtain ⟨m,w,x,p⟩:=ray
  unfold Cell28CrossRays.spacing at x
  unfold Cell28CrossRays.scale at p
  rw [Nat.mul_assoc] at x p
  unfold Goal
  rw [eq]
  intro below
  apply Cell28CrossLoop.purchase inv t j m w x p _ below
  rw [tube_fee,buyer_fee]
  exact (Cell28CrossLoop.geometry t j m w x p).2.2.2.2.2

def Remaining (E : ℕ→Prop) (L : ℕ) (domain : ℕ→Prop) (P : ℕ→Prop) :=
  ∀ h,domain h → ¬Row314CommonRank.Paid (Row314MiddleRaise.weight E L) h → Goal (Row314MiddleRaise.weight E L) P h

def Reduced (E : ℕ→Prop) (L : ℕ) (domain : ℕ→Prop) (P : ℕ→Prop) :=
  ∀ h,domain h → ¬Row314CommonRank.Paid (Row314MiddleRaise.weight E L) h → ¬Cell28MiddleCriterion.Cut h →
    Goal (Row314MiddleRaise.weight E L) P h

theorem buyer_iff (E : ℕ→Prop) (L : ℕ) (domain : ℕ→Prop) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    Remaining E L domain P ↔ Reduced E L domain P := by
  constructor
  · intro old h inside unpaid _
    exact old h inside unpaid
  intro reduced h inside unpaid
  by_cases cut : Cell28MiddleCriterion.Cut h
  · exact any_promotion E L h cut inv
  exact reduced h inside unpaid cut

theorem open_steps {L : ℕ} (large : 2^77<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Reduced Row314MiddleFootprints.Allowed L Row314MiddleFootprints.Explicit ReachesOne :=
  Cell28MiddleCriterion.open_steps large

#print axioms prices
#print axioms any_promotion
#print axioms buyer_iff
#print axioms open_steps
end CollatzConjecture.Cell28BuyerCuts
