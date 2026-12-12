import Collatz.Community.Ledger.Cell28MiddleCriterion
import Collatz.Community.Ledger.RebookedCrossedOrder
import Collatz.Community.Ledger.RebookedCrossedOverlap
namespace CollatzConjecture.Cell28MiddleSemantics
open Function
open ThreeRow224Price (Live)
open Row314MiddleFootprints (weight)
open Row314TariffBottom (parent)
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1800

def Ordinary (W : ℕ→ℕ) (b : ℕ) : Prop :=
  ∃ d, 0<d ∧ d%9=1 ∧ W d<W b ∧ RebookedCrossedOverlap.Contact b d ∧
    RebookedCrossedOverlap.Contact (9*b-1) (9*d-1)

private theorem loop_contact {j k o b : ℕ} (loop : Row314SeedContraction.Loop j k o b) (t : ℕ) :
    RebookedCrossedOverlap.Contact (b+2^(j+k)*t) (b+2^j*(3^o*t)) := by
  apply (Row314SeedContraction.transport_arm
    (RebookedCrossedOverlap.invariant (b+2^(j+k)*t)) loop t).mp
  exact RebookedCrossedOverlap.refl _

theorem contracted_ordinary {W h} (old : Row314SeedContraction.Contracted W h) :
    Ordinary W (82+288*h) := by
  obtain ⟨a,j,k,o,t,rfl,lo,hi,price⟩:=old
  let d:=Row314SeedContraction.parent (a+2^j*(3^o*t))
  refine ⟨d,by unfold d Row314SeedContraction.parent;omega,by unfold d Row314SeedContraction.parent;omega,price,?_,?_⟩
  · have claim:=loop_contact lo (288*t)
    convert claim using 1 <;> simp only [d,Row314SeedContraction.parent] <;> ring
  · have claim:=loop_contact hi (9*(288*t))
    have up (u : ℕ) : 9*(82+288*(a+u))-1=(9*(82+288*a)-1)+9*(288*u) := by omega
    change RebookedCrossedOverlap.Contact (9*(82+288*(a+2^(j+k)*t))-1)
      (9*(82+288*(a+2^j*(3^o*t)))-1)
    rw [up,up]
    convert claim using 1 <;> simp only [Row314SeedContraction.parent] <;> ring

theorem ordinary_of_contact {W b} (swap : Original54CrossedRank.Swapped W b)
    (meet : RebookedCrossedOverlap.Contact b (9*b-1)) : Ordinary W b := by
  obtain ⟨d,i,j,k,l,pos,row,price,higher,lower⟩:=swap
  obtain ⟨lo,hi⟩:=(RebookedCrossedOverlap.ordinary_iff ⟨i,j,higher⟩ ⟨k,l,lower⟩).mpr meet
  exact ⟨d,pos,row,price,lo,hi⟩


private theorem order_off (L t : ℕ) :
    ¬∀ c, Live c → c%288=82 → c<TwoHelperCatalog.B 4 t → weight L c<weight L (TwoHelperCatalog.B 4 t) := by
  let b:=TwoHelperCatalog.B 4 t
  let u:=(b-1523)/2304
  let c:=1522+2304*u
  have big : 4608≤b := by change _≤19051242651603663922+504857282956046106624*t;omega
  have size : c<b ∧ b≤2*c := by dsimp [c,u];omega
  have live : Live c:=RebookedCrossedOrder.raised_live u
  have row : c%288=82 := by dsimp [c];omega
  let E:=Row314MiddleFootprints.Allowed
  have fee:= (Row314MiddleRaise.protected_tariff E).fixed c (RebookedCrossedOrder.raised_class u)
  have positive : 0<Row314CompSixRank.price c := by
    unfold Row314CompSixRank.price Row314OwnThreeFourFive.price Row314OwnFourFive.price
    split_ifs <;> decide
  have bound : 2≤Row314MiddleRaise.price E c := by
    rw [fee]
    exact (by decide : 2≤Row314FootRank.high).trans (Nat.le_mul_of_pos_right _ positive)
  have level : weight L c=Row314MiddleRaise.price E c*c := ThreeRow314Price.at_open314 live row
  intro ordered
  have less:=ordered c live row size.1
  rw [level,Cell28MiddleRows.buyer_unit] at less
  have lim:=Nat.mul_le_mul_right c bound
  change _<b at less
  omega

theorem cut_data (L h : ℕ) (hit : Cell28MiddleCriterion.Cut h) :
    (∃ t,parent h=TwoHelperCatalog.B 4 t) ∧ Original54CrossedRank.Swapped (weight L) (parent h) := by
  rcases hit with ⟨r,v,checked,reg,cross,eq⟩|⟨t,j,ray,eq⟩
  · refine ⟨⟨r.start+r.step*v,eq⟩,?_⟩
    obtain ⟨pos,five,_⟩:=Cell28FloorTable.geometry r checked v
    obtain ⟨lo,hi⟩:=Cell28FloorTable.contacts r checked v
    simp only [cross,Bool.not_false,Cell28FloorTable.end0,Bool.false_eq_true,ite_false,ite_true] at lo hi
    rw [eq]
    exact ⟨Cell28FloorTable.helper r v,r.clock,0,r.clock,0,pos,by omega,
      (Cell28MiddleRows.prices L r checked reg v).2.2,hi,lo⟩
  refine ⟨⟨t,eq⟩,?_⟩
  obtain ⟨m,w,x,p⟩:=ray
  unfold Cell28CrossRays.spacing at x
  unfold Cell28CrossRays.scale at p
  rw [Nat.mul_assoc] at x p
  obtain ⟨lo,hi⟩:=Cell28CrossLoop.contacts t j m w x p
  obtain ⟨pos,unit,five,ns,ticketHit,small⟩:=Cell28CrossLoop.geometry t j m w x p
  have hp:=Cell28MiddleRows.unit L _ five (by unfold Row314OwnThreeFourFive.Raised;omega)
    (Or.inr (Or.inl (Cell28MiddleRows.in_ticket (1 : Fin 29) _ ticketHit)))
  rw [eq]
  refine ⟨_,61+2*j,0,61+2*j,0,pos,unit,?_,hi,lo⟩
  rw [hp,Cell28MiddleRows.buyer_unit];exact small

theorem paid_iff_ordinary (L h : ℕ) (hit : Cell28MiddleCriterion.Cut h) :
    Row314CommonRank.Paid (weight L) h ↔ Ordinary (weight L) (parent h) := by
  obtain ⟨⟨t,e⟩,swap⟩:=cut_data L h hit
  constructor
  · rintro (⟨k,meet⟩|contract|donor|⟨_,order⟩)
    · exact ordinary_of_contact swap ⟨k,k,meet⟩
    · exact contracted_ordinary contract
    · exact donor
    · have eq : Row314CommonRank.parent h=TwoHelperCatalog.B 4 t:=e
      rw [eq] at order
      exact False.elim (order_off L t order)
  · exact fun p=>Or.inr (Or.inr (Or.inl p))

theorem unpaid_obstruction (L h : ℕ) (hit : Cell28MiddleCriterion.Cut h)
    (unpaid : ¬Row314CommonRank.Paid (weight L) h) :
    ¬ReachesOne (parent h) ∨ ¬ReachesOne (9*parent h-1) := by
  classical
  by_contra! both
  have meet:=RebookedCrossedOverlap.both_reach both.1 both.2
  exact unpaid ((paid_iff_ordinary L h hit).mpr (ordinary_of_contact (cut_data L h hit).2 meet))

#print axioms unpaid_obstruction
#print axioms cut_data
#print axioms paid_iff_ordinary
end CollatzConjecture.Cell28MiddleSemantics
