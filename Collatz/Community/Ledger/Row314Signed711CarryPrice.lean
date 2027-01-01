import Collatz.Community.Ledger.Row314Signed711Carry

namespace CollatzConjecture.Row314Signed711CarryPrice
open ThreeHeightSixGateCertificates (Gate)
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314Signed711PaidCore (face)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def owner (j : ℕ) := 1939655927366578 + 2282521714753536*j
private def ticket : Row314FootOne.Ticket := Row314IndependentOwnOne.replace2187_82[9]'(by decide +kernel)
private def gate : Gate := Row314FootRank.b59049_3179[6]'(by decide +kernel)
private theorem ticket_mem : ticket ∈ Row314IndependentOwnOne.replace2187_82 := by
  unfold ticket
  exact List.getElem_mem (by decide +kernel)
private theorem gate_mem : gate ∈ Row314FootRank.b59049_3179 := by
  unfold gate
  exact List.getElem_mem (by decide +kernel)

theorem used (j : ℕ) : CheapSix (owner j) := by
  apply Or.inl
  refine ⟨?_,Row314IndependentOwnOne.replace2187_82,
    Row314TwoFamilyIndependentOne.Used.breplace2187_82,ticket,ticket_mem,50178+59049*j,?_⟩
  · unfold owner
    omega
  · change 1939655927366578+2282521714753536*j = 40106558386+38654705664*(50178+59049*j)
    omega

theorem edge (j : ℕ) : Row314CarrySix.Edge (owner j) (face j) := by
  refine ⟨⟨286747570,272097792⟩,Row314FootRank.b59049_3179,Row314CarrySix.Book.b59049_3179,
    gate,gate_mem,7128524+8388608*j,?_,?_⟩
  · change 1939655927366578+2282521714753536*j = 286747570+272097792*(7128524+8388608*j)
    omega
  · change 186206969027191186+219122084616339456*j = 27527766418+26121388032*(7128524+8388608*j)
    omega

theorem legacy (j : ℕ) : Row314RebookCompSix.LegacyH1 (face j) := by
  refine ⟨?_,Row314FootRank.b59049_3179,Row314FootRank.CompanionBook.of59049_3179,
    (by decide +kernel),gate,gate_mem,?_⟩
  · unfold face
    omega
  · change (186206969027191186+219122084616339456*j)%26121388032 = 27527766418%26121388032
    omega

theorem shield (j : ℕ) : Shield (face j) :=
  Row314CarrySixShield.Shield.seed (.seed (.inl (legacy j))) (.inr ⟨_,used j,edge j⟩)

theorem price (j : ℕ) (nd : ¬Discounted (face j)) : old (face j) = Row314CriticalOriginal.L * face j :=
  Row314CriticalOriginal.at_shield (by unfold face; omega) (shield j) nd

theorem funded (j : ℕ) {P : ℕ → Prop} (iv : Inv P)
    (nd : ¬Discounted (face j)) (below : Below old P (face j)) : Q P (face j) :=
  Row314Signed711Carry.priced j iv (price j nd) below

#print axioms used
#print axioms edge
#print axioms shield
#print axioms price
#print axioms funded
end CollatzConjecture.Row314Signed711CarryPrice
