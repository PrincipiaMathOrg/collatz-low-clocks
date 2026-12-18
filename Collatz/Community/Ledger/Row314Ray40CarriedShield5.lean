import Collatz.Community.Ledger.DirectFortyReceipts
import Collatz.Community.Ledger.Row314CarrySixCatalog
import Collatz.Community.Ledger.Row314TwoFamilyIndependentOneBooks

/-! Five carried Shield purchases on the 33-clock ray-40 helper
(kelvinleung n-511c44f812). Each row v=r+m*u: Shield (helper v) via
LegacyH1 gate + CheapSix SixDonor source + CarrySix Edge, then
DirectFortyReceipts.paid_shield at original ix (tOf v), arbitrary extra.
Plain: five whole congruence classes, t-measure 5632/2^37 per note;
pointwise DirectOriginalObstruction condition remains open. -/
namespace CollatzConjecture.Row314Ray40CarriedShield5
set_option exponentiation.threshold 2048
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000
open ThreeHeightSixGateCertificates (value)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open DirectFortyReceipts (helper ix tOf)


theorem shield_0 (u : ℕ) : Shield (helper (2994598+8388608*u)) := by
  have gate_mem : (Row314FootRank.b243_23[0]'(by decide)) ∈ Row314FootRank.b243_23 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_23[0]'(by decide)).form = ⟨2584594,2359296⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_65[0]'(by decide)) ∈
      Row314IndependentOwnOne.replace729_65 := List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_65[0]'(by decide)).gate.form =
      ⟨4337074,3981312⟩ := by decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨44600783494852018+124937789194027008*u, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by unfold helper; omega, _, .of243_23, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; unfold helper; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_65, _, ticket_mem, 11202534112+31381059609*u, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1226674,1119744⟩, _, .b243_23, _, gate_mem, 39831232401+111577100832*u, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value helper; ring

theorem paid_0 (extra : ℕ → Prop) (u : ℕ) :
    Row314CommonRank.Paid (FifthBatchPhysical.cost extra) (ix (tOf (2994598+8388608*u))) :=
  DirectFortyReceipts.paid_shield extra _ (by unfold helper; omega) (shield_0 u)

#print axioms shield_0
#print axioms paid_0

theorem shield_1 (u : ℕ) : Shield (helper (5450918+16777216*u)) := by
  have gate_mem : (Row314FootRank.b2187_747[19]'(by decide)) ∈ Row314FootRank.b2187_747 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b2187_747[19]'(by decide)).form = ⟨4748050,3538944⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_547[30]'(by decide)) ∈
      Row314IndependentOwnOne.replace729_547 := List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_547[30]'(by decide)).gate.form =
      ⟨1328050,1769472⟩ := by decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨487107524574462898+1499253470328324096*u, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by unfold helper; omega, _, .of2187_747, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; unfold helper; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_547, _, ticket_mem, 275284109934+847288609443*u, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨13520818,10077696⟩, _, .b2187_747, _, gate_mem, 48335207230+148769467776*u, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value helper; ring

theorem paid_1 (extra : ℕ → Prop) (u : ℕ) :
    Row314CommonRank.Paid (FifthBatchPhysical.cost extra) (ix (tOf (5450918+16777216*u))) :=
  DirectFortyReceipts.paid_shield extra _ (by unfold helper; omega) (shield_1 u)

#print axioms shield_1
#print axioms paid_1

theorem shield_2 (u : ℕ) : Shield (helper (6609958+16777216*u)) := by
  have gate_mem : (Row314FootRank.b729_269[0]'(by decide)) ∈ Row314FootRank.b729_269 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b729_269[0]'(by decide)).form = ⟨6461074,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_227[0]'(by decide)) ∈
      Row314IndependentOwnOne.replace729_227 := List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_227[0]'(by decide)).gate.form =
      ⟨9203122,3981312⟩ := by decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨147670550603574706+374813367582081024*u, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by unfold helper; omega, _, .of729_269, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; unfold helper; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_227, _, ticket_mem, 37090926457+94143178827*u, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨4599730,3359232⟩, _, .b729_269, _, gate_mem, 43959616543+111577100832*u, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value helper; ring

theorem paid_2 (extra : ℕ → Prop) (u : ℕ) :
    Row314CommonRank.Paid (FifthBatchPhysical.cost extra) (ix (tOf (6609958+16777216*u))) :=
  DirectFortyReceipts.paid_shield extra _ (by unfold helper; omega) (shield_2 u)

#print axioms shield_2
#print axioms paid_2

theorem shield_3 (u : ℕ) : Shield (helper (12772774+16777216*u)) := by
  have gate_mem : (Row314FootRank.b81_69[0]'(by decide)) ∈ Row314FootRank.b81_69 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b81_69[0]'(by decide)).form = ⟨8750098,4718592⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace243_119[0]'(by decide)) ∈
      Row314IndependentOwnOne.replace243_119 := List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace243_119[0]'(by decide)).gate.form =
      ⟨1977778,1327104⟩ := by decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨31705740710522290+41645929731342336*u, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by unfold helper; omega, _, .of81_69, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; unfold helper; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace243_119, _, ticket_mem, 23890923928+31381059609*u, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨692146,373248⟩, _, .b81_69, _, gate_mem, 84945507303+111577100832*u, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value helper; ring

theorem paid_3 (extra : ℕ → Prop) (u : ℕ) :
    Row314CommonRank.Paid (FifthBatchPhysical.cost extra) (ix (tOf (12772774+16777216*u))) :=
  DirectFortyReceipts.paid_shield extra _ (by unfold helper; omega) (shield_3 u)

#print axioms shield_3
#print axioms paid_3

theorem shield_4 (u : ℕ) : Shield (helper (28903014+33554432*u)) := by
  have gate_mem : (Row314FootRank.b243_55[0]'(by decide)) ∈ Row314FootRank.b243_55 :=
    List.getElem_mem _
  have gate_form : (Row314FootRank.b243_55[0]'(by decide)).form = ⟨11581138,9437184⟩ := by
    decide +kernel
  have ticket_mem : (Row314IndependentOwnOne.replace729_92[0]'(by decide)) ∈
      Row314IndependentOwnOne.replace729_92 := List.getElem_mem _
  have ticket_form : (Row314IndependentOwnOne.replace729_92[0]'(by decide)).gate.form =
      ⟨4484530,3981312⟩ := by decide +kernel
  refine .seed (.seed (Or.inl ?_)) (Or.inr ⟨107618531757305266+124937789194027008*u, ?_, ?_⟩)
  · unfold Row314RebookCompSix.LegacyH1
    refine ⟨by unfold helper; omega, _, .of243_55, by decide +kernel, _, gate_mem, ?_⟩
    rw [gate_form]; dsimp only; unfold helper; omega
  · unfold CheapSix
    refine Or.inl ?_
    unfold Row314TwoFamilyIndependentOne.SixDonor
    refine ⟨by omega, _, .breplace729_92, _, ticket_mem, 27030921403+31381059609*u, ?_⟩
    rw [ticket_form]; unfold value; ring
  · unfold Row314CarrySix.Edge
    refine ⟨⟨1374130,1119744⟩, _, .b243_55, _, gate_mem, 96109942769+111577100832*u, ?_, ?_⟩
    · unfold value; ring
    · rw [gate_form]; unfold value helper; ring

theorem paid_4 (extra : ℕ → Prop) (u : ℕ) :
    Row314CommonRank.Paid (FifthBatchPhysical.cost extra) (ix (tOf (28903014+33554432*u))) :=
  DirectFortyReceipts.paid_shield extra _ (by unfold helper; omega) (shield_4 u)

#print axioms shield_4
#print axioms paid_4

end CollatzConjecture.Row314Ray40CarriedShield5
