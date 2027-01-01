import Collatz.Community.Ledger.Row314Signed69GCarry

namespace CollatzConjecture.Row314Signed69GCarryPrice
open ThreeHeightSixGateCertificates (Gate)
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314Signed69GPaidCore (face)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def owner (j : ℕ) := 2976084171298738 + 6086724572676096*j
private def ticket : Row314FootOne.Ticket := Row314IndependentOwnOne.replace2187_2053[8]'(by decide +kernel)
private def gate : Gate := Row314FootRank.b19683_12894[7]'(by decide +kernel)
private theorem ticket_mem : ticket ∈ Row314IndependentOwnOne.replace2187_2053 := by
  unfold ticket
  exact List.getElem_mem (by decide +kernel)
private theorem gate_mem : gate ∈ Row314FootRank.b19683_12894 := by
  unfold gate
  exact List.getElem_mem (by decide +kernel)

theorem used (j : ℕ) : CheapSix (owner j) := by
  apply Or.inl
  refine ⟨?_,Row314IndependentOwnOne.replace2187_2053,
    Row314TwoFamilyIndependentOne.Used.breplace2187_2053,ticket,ticket_mem,9622+19683*j,?_⟩
  · unfold owner
    omega
  · change 2976084171298738+6086724572676096*j = 599548106674+309237645312*(9622+19683*j)
    omega

theorem edge (j : ℕ) : Row314CarrySix.Edge (owner j) (face j) := by
  refine ⟨⟨150115762,90699264⟩,Row314FootRank.b19683_12894,Row314CarrySix.Book.b19683_12894,
    gate,gate_mem,32812659+67108864*j,?_,?_⟩
  · change 2976084171298738+6086724572676096*j = 150115762+90699264*(32812659+67108864*j)
    omega
  · change 9763044123945496978+19967499960663932928*j = 492454744210+297538935552*(32812659+67108864*j)
    omega

theorem legacy (j : ℕ) : Row314RebookCompSix.LegacyH1 (face j) := by
  refine ⟨?_,Row314FootRank.b19683_12894,Row314FootRank.CompanionBook.of19683_12894,
    (by decide +kernel),gate,gate_mem,?_⟩
  · unfold face
    omega
  · change (9763044123945496978+19967499960663932928*j)%297538935552 = 492454744210%297538935552
    omega

theorem shield (j : ℕ) : Shield (face j) :=
  Row314CarrySixShield.Shield.seed (.seed (.inl (legacy j))) (.inr ⟨_,used j,edge j⟩)

theorem price (j : ℕ) (nd : ¬Discounted (face j)) : old (face j) = Row314CriticalOriginal.L * face j :=
  Row314CriticalOriginal.at_shield (by unfold face; omega) (shield j) nd

theorem funded (j : ℕ) {P : ℕ → Prop} (iv : Inv P)
    (nd : ¬Discounted (face j)) (below : Below old P (face j)) : Q P (face j) :=
  Row314Signed69GCarry.priced j iv (price j nd) below

#print axioms used
#print axioms edge
#print axioms shield
#print axioms price
#print axioms funded
end CollatzConjecture.Row314Signed69GCarryPrice
