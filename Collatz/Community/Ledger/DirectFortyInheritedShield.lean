import Collatz.Community.Ledger.DirectFortyReceipts
import Collatz.Community.Ledger.Row314ConditionalInteriorCore
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints
namespace CollatzConjecture.DirectFortyInheritedShield
open ThreeHeightSixGateCertificates (Form value)
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2048

theorem transition_of {b v j : ℕ}
    (src : b = 11552914+3981312*j)
    (dst : DirectFortyReceipts.helper v = 6498514+2239488*j)
    (row : DirectFortyReceipts.helper v % 576 = 82) :
    Row314ConditionalInterior.Transition b (DirectFortyReceipts.helper v) := by
  refine ⟨row, ⟨11552914,3981312⟩, Row314JointInterior.b13824_12466,
    .p13824_12466, Row314JointInterior.b13824_12466[0]'(by decide +kernel),
    List.getElem_mem (by decide +kernel), j, ?_, ?_⟩
  · exact src
  · have gate : (Row314JointInterior.b13824_12466[0]'(by decide +kernel)).gate.form
        = ⟨6498514,2239488⟩ := by decide +kernel
    rw [gate]
    exact dst

theorem shield_of {b v j : ℕ}
    (direct : Row314RepriceLower.DirectImages b)
    (src : b = 11552914+3981312*j)
    (dst : DirectFortyReceipts.helper v = 6498514+2239488*j)
    (row : DirectFortyReceipts.helper v % 576 = 82) :
    Row314TwoFamilyIndependentFootprints.Shield (DirectFortyReceipts.helper v) :=
  Row314CarrySixShield.Shield.next
    (Row314CarrySixShield.direct direct) (transition_of src dst row)


theorem shield_ray4 (u : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield
      (DirectFortyReceipts.helper (14719078+33554432*u)) := by
  apply shield_of (b := 5086988434+4831838208*(169946923+387420489*u)) (j := 206252622492+470184984576*u)
  · exact Row314RepriceLower.DirectImages.ray4 _
  · omega
  · unfold DirectFortyReceipts.helper; omega
  · unfold DirectFortyReceipts.helper; omega

theorem paid_ray4 (extra : ℕ → Prop) (u : ℕ) :
    Row314CommonRank.Paid (FifthBatchPhysical.cost extra)
      (DirectFortyReceipts.ix (DirectFortyReceipts.tOf (14719078+33554432*u))) :=
  DirectFortyReceipts.paid_shield extra _ (by unfold DirectFortyReceipts.helper; omega)
    (shield_ray4 u)

theorem shield_ray9 (u : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield
      (DirectFortyReceipts.helper (156764262+536870912*u)) := by
  apply shield_of (b := 136744552594+77309411328*(113125306+387420489*u)) (j := 2196675605904+7522959753216*u)
  · exact Row314RepriceLower.DirectImages.ray9 _
  · omega
  · unfold DirectFortyReceipts.helper; omega
  · unfold DirectFortyReceipts.helper; omega

theorem paid_ray9 (extra : ℕ → Prop) (u : ℕ) :
    Row314CommonRank.Paid (FifthBatchPhysical.cost extra)
      (DirectFortyReceipts.ix (DirectFortyReceipts.tOf (156764262+536870912*u))) :=
  DirectFortyReceipts.paid_shield extra _ (by unfold DirectFortyReceipts.helper; omega)
    (shield_ray9 u)

theorem shield_ray10 (u : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield
      (DirectFortyReceipts.helper (467994726+536870912*u)) := by
  apply shield_of (b := 154156157074+77309411328*(337717579+387420489*u)) (j := 6557825003856+7522959753216*u)
  · exact Row314RepriceLower.DirectImages.ray10 _
  · omega
  · unfold DirectFortyReceipts.helper; omega
  · unfold DirectFortyReceipts.helper; omega

theorem paid_ray10 (extra : ℕ → Prop) (u : ℕ) :
    Row314CommonRank.Paid (FifthBatchPhysical.cost extra)
      (DirectFortyReceipts.ix (DirectFortyReceipts.tOf (467994726+536870912*u))) :=
  DirectFortyReceipts.paid_shield extra _ (by unfold DirectFortyReceipts.helper; omega)
    (shield_ray10 u)

theorem shield_ray15 (u : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield
      (DirectFortyReceipts.helper (1331242086+2147483648*u)) := by
  apply shield_of (b := 357017716882+309237645312*(240165022+387420489*u)) (j := 18654168838461+30091839012864*u)
  · exact Row314RepriceLower.DirectImages.ray15 _
  · omega
  · unfold DirectFortyReceipts.helper; omega
  · unfold DirectFortyReceipts.helper; omega

theorem paid_ray15 (extra : ℕ → Prop) (u : ℕ) :
    Row314CommonRank.Paid (FifthBatchPhysical.cost extra)
      (DirectFortyReceipts.ix (DirectFortyReceipts.tOf (1331242086+2147483648*u))) :=
  DirectFortyReceipts.paid_shield extra _ (by unfold DirectFortyReceipts.helper; omega)
    (shield_ray15 u)

theorem shield_ray16 (u : ℕ) :
    Row314TwoFamilyIndependentFootprints.Shield
      (DirectFortyReceipts.helper (547693670+2147483648*u)) := by
  apply shield_of (b := 498764220562+309237645312*(98807619+387420489*u)) (j := 7674614784573+30091839012864*u)
  · exact Row314RepriceLower.DirectImages.ray16 _
  · omega
  · unfold DirectFortyReceipts.helper; omega
  · unfold DirectFortyReceipts.helper; omega

theorem paid_ray16 (extra : ℕ → Prop) (u : ℕ) :
    Row314CommonRank.Paid (FifthBatchPhysical.cost extra)
      (DirectFortyReceipts.ix (DirectFortyReceipts.tOf (547693670+2147483648*u))) :=
  DirectFortyReceipts.paid_shield extra _ (by unfold DirectFortyReceipts.helper; omega)
    (shield_ray16 u)

#print axioms transition_of
#print axioms shield_of
#print axioms shield_ray4
#print axioms paid_ray4
#print axioms shield_ray9
#print axioms paid_ray9
#print axioms shield_ray10
#print axioms paid_ray10
#print axioms shield_ray15
#print axioms paid_ray15
#print axioms shield_ray16
#print axioms paid_ray16
end CollatzConjecture.DirectFortyInheritedShield
