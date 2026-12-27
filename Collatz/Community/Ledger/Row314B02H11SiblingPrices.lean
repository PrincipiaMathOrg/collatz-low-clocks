import Collatz.Community.Ledger.Row314CriticalOriginal

namespace CollatzConjecture.Row314B02H11SiblingPrices

open ThreeHeightSixGateCertificates (Gate value)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314CriticalOriginal (old L)
open private Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 60000
set_option maxHeartbeats 20000000

def receiver (j : ℕ) : ℕ := 16239699611794+80244904034304*j
def sibling (j : ℕ) : ℕ := 16021119240082+79164837199872*j
def sender (j : ℕ) : ℕ := 928194994+4586471424*j
private def ticket : Row314FootOne.Ticket :=
  Row314IndependentOwnOne.replace729_286[8]'(by decide +kernel)
private theorem ticket_mem : ticket ∈ Row314IndependentOwnOne.replace729_286 := by
  unfold ticket
  exact List.getElem_mem (by decide +kernel)

theorem cheap (j : ℕ) : CheapSix (sender j) := by
  apply Or.inl
  refine ⟨?_,Row314IndependentOwnOne.replace729_286,
    Row314TwoFamilyIndependentOne.Used.breplace729_286,ticket,ticket_mem,15+81*j,?_⟩
  · unfold sender
    omega
  · change 928194994+4586471424*j = 78848434+56623104*(15+81*j)
    ring

private def receiverGate : Gate := Row314FootRank.b243_227[7]'(by decide +kernel)

private theorem receiverMem : receiverGate ∈ Row314FootRank.b243_227 := by
  unfold receiverGate
  exact List.getElem_mem (by decide +kernel)

private theorem receiverEdge (j : ℕ) : Row314CarrySix.Edge (sender j) (receiver j) := by
  refine ⟨⟨2166706,1119744⟩,Row314FootRank.b243_227,Row314CarrySix.Book.b243_227,
    receiverGate,receiverMem,827+4096*j,?_,?_⟩
  · change 928194994+4586471424*j = 2166706+1119744*(827+4096*j)
    ring
  · change 16239699611794+80244904034304*j = 37908684946+19591041024*(827+4096*j)
    ring

private theorem receiverLegacy (j : ℕ) : Row314RebookCompSix.LegacyH1 (receiver j) := by
  refine ⟨?_, Row314FootRank.b243_227, Row314FootRank.CompanionBook.of243_227,
    (by decide +kernel), receiverGate, receiverMem, ?_⟩
  · unfold receiver
    omega
  · change (16239699611794+80244904034304*j)%19591041024=37908684946%19591041024
    omega

theorem receiver_shield (j : ℕ) : Shield (receiver j) :=
  Row314CarrySixShield.Shield.seed (.seed (.inl (receiverLegacy j))) (.inr ⟨_,cheap j,receiverEdge j⟩)

private def siblingGate : Gate := Row314FootRank.b243_227[8]'(by decide +kernel)

private theorem siblingMem : siblingGate ∈ Row314FootRank.b243_227 := by
  unfold siblingGate
  exact List.getElem_mem (by decide +kernel)

private theorem siblingEdge (j : ℕ) : Row314CarrySix.Edge (sender j) (sibling j) := by
  refine ⟨⟨2166706,1119744⟩,Row314FootRank.b243_227,Row314CarrySix.Book.b243_227,
    siblingGate,siblingMem,827+4096*j,?_,?_⟩
  · change 928194994+4586471424*j = 2166706+1119744*(827+4096*j)
    ring
  · change 16021119240082+79164837199872*j = 37398448018+19327352832*(827+4096*j)
    ring

private theorem siblingLegacy (j : ℕ) : Row314RebookCompSix.LegacyH1 (sibling j) := by
  refine ⟨?_, Row314FootRank.b243_227, Row314FootRank.CompanionBook.of243_227,
    (by decide +kernel), siblingGate, siblingMem, ?_⟩
  · unfold sibling
    omega
  · change (16021119240082+79164837199872*j)%19327352832=37398448018%19327352832
    omega

theorem sibling_shield (j : ℕ) : Shield (sibling j) :=
  Row314CarrySixShield.Shield.seed (.seed (.inl (siblingLegacy j))) (.inr ⟨_,cheap j,siblingEdge j⟩)

theorem sibling_cap (j : ℕ) : old (sibling j) ≤ L*sibling j :=
  Row314CriticalOriginal.cap_shield (by unfold sibling; omega) (sibling_shield j)

theorem receiver_price (j : ℕ) (retained : ¬Discounted (receiver j)) :
    old (receiver j) = L*receiver j :=
  Row314CriticalOriginal.at_shield (by unfold receiver; omega) (receiver_shield j) retained

theorem earlier (j : ℕ) (retained : ¬Discounted (receiver j)) :
    old (sibling j) < old (receiver j) := by
  rw [receiver_price j retained]
  exact lt_of_le_of_lt (sibling_cap j)
    (Nat.mul_lt_mul_of_pos_left (by unfold sibling receiver; omega) Row314CriticalOriginal.lp)

theorem receiver_register (j : ℕ) :
    receiver j = 4640914+9437184*(1720820+8503056*j) := by unfold receiver; ring

#print axioms cheap
#print axioms receiver_shield
#print axioms sibling_shield
#print axioms sibling_cap
#print axioms receiver_price
#print axioms earlier
#print axioms receiver_register
end CollatzConjecture.Row314B02H11SiblingPrices
