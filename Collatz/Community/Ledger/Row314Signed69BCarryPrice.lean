import Collatz.Community.Ledger.Row314Signed69BCarry

namespace CollatzConjecture.Row314Signed69BCarryPrice
open ThreeHeightSixGateCertificates (Gate)
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314Signed69BPaidCore (face)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def owner (j : ℕ) := 1378641891250 + 5283615080448*j
private def ticket : Row314FootOne.Ticket := Row314IndependentOwnOne.replace729_473[5]'(by decide +kernel)
private def gate : Gate := Row314FootRank.b2187_651[15]'(by decide +kernel)
private theorem ticket_mem : ticket ∈ Row314IndependentOwnOne.replace729_473 := by
  unfold ticket
  exact List.getElem_mem (by decide +kernel)
private theorem gate_mem : gate ∈ Row314FootRank.b2187_651 := by
  unfold gate
  exact List.getElem_mem (by decide +kernel)

theorem used (j : ℕ) : CheapSix (owner j) := by
  apply Or.inl
  refine ⟨?_,Row314IndependentOwnOne.replace729_473,
    Row314TwoFamilyIndependentOne.Used.breplace729_473,ticket,ticket_mem,569+2187*j,?_⟩
  · unfold owner
    omega
  · change 1378641891250+5283615080448*j = 3983921074+2415919104*(569+2187*j)
    omega

theorem edge (j : ℕ) : Row314CarrySix.Edge (owner j) (face j) := by
  refine ⟨⟨13078450,10077696⟩,Row314FootRank.b2187_651,Row314CarrySix.Book.b2187_651,
    gate,gate_mem,136800+524288*j,?_,?_⟩
  · change 1378641891250+5283615080448*j = 13078450+10077696*(136800+524288*j)
    omega
  · change 1005029938721170+3851755393646592*j = 9534189970+7346640384*(136800+524288*j)
    omega

theorem legacy (j : ℕ) : Row314RebookCompSix.LegacyH1 (face j) := by
  refine ⟨?_,Row314FootRank.b2187_651,Row314FootRank.CompanionBook.of2187_651,
    (by decide +kernel),gate,gate_mem,?_⟩
  · unfold face
    omega
  · change (1005029938721170+3851755393646592*j)%7346640384 = 9534189970%7346640384
    omega

theorem shield (j : ℕ) : Shield (face j) :=
  Row314CarrySixShield.Shield.seed (.seed (.inl (legacy j))) (.inr ⟨_,used j,edge j⟩)

theorem price (j : ℕ) (nd : ¬Discounted (face j)) : old (face j) = Row314CriticalOriginal.L * face j :=
  Row314CriticalOriginal.at_shield (by unfold face; omega) (shield j) nd

theorem funded (j : ℕ) {P : ℕ → Prop} (iv : Inv P)
    (nd : ¬Discounted (face j)) (below : Below old P (face j)) : Q P (face j) :=
  Row314Signed69BCarry.priced j iv (price j nd) below

#print axioms used
#print axioms edge
#print axioms shield
#print axioms price
#print axioms funded
end CollatzConjecture.Row314Signed69BCarryPrice
