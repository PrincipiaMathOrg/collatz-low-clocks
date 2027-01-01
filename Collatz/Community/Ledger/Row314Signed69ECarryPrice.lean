import Collatz.Community.Ledger.Row314Signed69ECarry

namespace CollatzConjecture.Row314Signed69ECarryPrice
open ThreeHeightSixGateCertificates (Gate)
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314Signed69EPaidCore (face)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def owner (j : ℕ) := 936250088676274 + 1014454095446016*j
private def ticket : Row314FootOne.Ticket := Row314IndependentOwnOne.replace729_156[1]'(by decide +kernel)
private def gate : Gate := Row314FootRank.b6561_2747[5]'(by decide +kernel)
private theorem ticket_mem : ticket ∈ Row314IndependentOwnOne.replace729_156 := by
  unfold ticket
  exact List.getElem_mem (by decide +kernel)
private theorem gate_mem : gate ∈ Row314FootRank.b6561_2747 := by
  unfold gate
  exact List.getElem_mem (by decide +kernel)

theorem used (j : ℕ) : CheapSix (owner j) := by
  apply Or.inl
  refine ⟨?_,Row314IndependentOwnOne.replace729_156,
    Row314TwoFamilyIndependentOne.Used.breplace729_156,ticket,ticket_mem,6054+6561*j,?_⟩
  · unfold owner
    omega
  · change 936250088676274+1014454095446016*j = 187736316850+154618822656*(6054+6561*j)
    omega

theorem edge (j : ℕ) : Row314CarrySix.Edge (owner j) (face j) := by
  refine ⟨⟨42892210,30233088⟩,Row314FootRank.b6561_2747,Row314CarrySix.Book.b6561_2747,
    gate,gate_mem,30967728+33554432*j,?_,?_⟩
  · change 936250088676274+1014454095446016*j = 42892210+30233088*(30967728+33554432*j)
    omega
  · change 147425683963320758674+159739999685311463424*j = 6753978904978+4760622968832*(30967728+33554432*j)
    omega

theorem legacy (j : ℕ) : Row314RebookCompSix.LegacyH1 (face j) := by
  refine ⟨?_,Row314FootRank.b6561_2747,Row314FootRank.CompanionBook.of6561_2747,
    (by decide +kernel),gate,gate_mem,?_⟩
  · unfold face
    omega
  · change (147425683963320758674+159739999685311463424*j)%4760622968832 = 6753978904978%4760622968832
    omega

theorem shield (j : ℕ) : Shield (face j) :=
  Row314CarrySixShield.Shield.seed (.seed (.inl (legacy j))) (.inr ⟨_,used j,edge j⟩)

theorem price (j : ℕ) (nd : ¬Discounted (face j)) : old (face j) = Row314CriticalOriginal.L * face j :=
  Row314CriticalOriginal.at_shield (by unfold face; omega) (shield j) nd

theorem funded (j : ℕ) {P : ℕ → Prop} (iv : Inv P)
    (nd : ¬Discounted (face j)) (below : Below old P (face j)) : Q P (face j) :=
  Row314Signed69ECarry.priced j iv (price j nd) below

#print axioms used
#print axioms edge
#print axioms shield
#print axioms price
#print axioms funded
end CollatzConjecture.Row314Signed69ECarryPrice
