import Collatz.Community.Ledger.Row314Signed69ACarry

namespace CollatzConjecture.Row314Signed69ACarryPrice
open ThreeHeightSixGateCertificates (Gate)
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314Signed69APaidCore (face)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def owner (j : ℕ) := 204505206706 + 1761205026816*j
private def ticket : Row314FootOne.Ticket := Row314IndependentOwnOne.replace729_473[5]'(by decide +kernel)
private def gate : Gate := Row314FootRank.b729_408[4]'(by decide +kernel)
private theorem ticket_mem : ticket ∈ Row314IndependentOwnOne.replace729_473 := by
  unfold ticket
  exact List.getElem_mem (by decide +kernel)
private theorem gate_mem : gate ∈ Row314FootRank.b729_408 := by
  unfold gate
  exact List.getElem_mem (by decide +kernel)

theorem used (j : ℕ) : CheapSix (owner j) := by
  apply Or.inl
  refine ⟨?_,Row314IndependentOwnOne.replace729_473,
    Row314TwoFamilyIndependentOne.Used.breplace729_473,ticket,ticket_mem,83+729*j,?_⟩
  · unfold owner
    omega
  · change 204505206706+1761205026816*j = 3983921074+2415919104*(83+729*j)
    omega

theorem edge (j : ℕ) : Row314CarrySix.Edge (owner j) (face j) := by
  refine ⟨⟨5240242,3359232⟩,Row314FootRank.b729_408,Row314CarrySix.Book.b729_408,
    gate,gate_mem,60877+524288*j,?_,?_⟩
  · change 204505206706+1761205026816*j = 5240242+3359232*(60877+524288*j)
    omega
  · change 149084295688594+1283918464548864*j = 3820136338+2448880128*(60877+524288*j)
    omega

theorem legacy (j : ℕ) : Row314RebookCompSix.LegacyH1 (face j) := by
  refine ⟨?_,Row314FootRank.b729_408,Row314FootRank.CompanionBook.of729_408,
    (by decide +kernel),gate,gate_mem,?_⟩
  · unfold face
    omega
  · change (149084295688594+1283918464548864*j)%2448880128 = 3820136338%2448880128
    omega

theorem shield (j : ℕ) : Shield (face j) :=
  Row314CarrySixShield.Shield.seed (.seed (.inl (legacy j))) (.inr ⟨_,used j,edge j⟩)

theorem price (j : ℕ) (nd : ¬Discounted (face j)) : old (face j) = Row314CriticalOriginal.L * face j :=
  Row314CriticalOriginal.at_shield (by unfold face; omega) (shield j) nd

theorem funded (j : ℕ) {P : ℕ → Prop} (iv : Inv P)
    (nd : ¬Discounted (face j)) (below : Below old P (face j)) : Q P (face j) :=
  Row314Signed69ACarry.priced j iv (price j nd) below

#print axioms used
#print axioms edge
#print axioms shield
#print axioms price
#print axioms funded
end CollatzConjecture.Row314Signed69ACarryPrice
