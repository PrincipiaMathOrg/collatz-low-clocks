import Collatz.Community.Ledger.EvenWordCurrentTransfer
import Collatz.Community.Ledger.Row314ShieldFloorCuts

namespace CollatzConjecture.EvenWordShieldFloorTransfer
open Function
open EvenWordCurrentTransfer (caller helper explicit affordable lower upper free50)
open Row314ShieldFloor (joint)
open private chart_mod from Collatz.Community.Ledger.EvenWordCurrentTransfer

private theorem helper_phase (z : ℕ) : helper z%576=82 :=
  chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)

theorem affordable_joint (z L : ℕ) : joint L (helper z)<joint L (caller z) := by
  have notRemoved : ¬Row314ShieldFloor.Removed (helper z) := by
    intro hit
    obtain ⟨t,form,_,_⟩ := Row314ShieldFloor.kept_removed_iff.mp hit
    have phase := helper_phase z
    rw [form,(Row314Floor127PromotionAudit.caller_residues t).2.1] at phase
    omega
  rw [Row314ShieldFloor.unchanged notRemoved L]
  exact (affordable z L).trans_le (Row314ShieldFloor.joint_mono L (caller z))

theorem paid_current (z L : ℕ) :
    ∃ h, caller z=82+288*h ∧ Row314ShieldFloor.Explicit' h ∧ Row314CommonRank.Paid (joint L) h := by
  obtain ⟨h,form,_,special,named,checked⟩ := explicit z
  have phase : caller z%576=82 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  have even : h%2=0 := by rw [form] at phase; omega
  have inShield : Row314TwoFamilyIndependentFootprints.Shield (82+288*h) := by
    rw [←form]
    exact EvenWordCurrentTransfer.caller_shield z
  have pos : 0<helper z := by unfold helper; omega
  have residue : helper z%9=1 := chart_mod _ _ _ _ _ (by decide +kernel) (by decide +kernel)
  refine ⟨h,form,⟨Or.inl ⟨even,inShield⟩,special,named,checked⟩,Or.inr (Or.inr (Or.inl
    ⟨helper z,pos,residue,?_,⟨8,4,?_⟩,⟨30,26,?_⟩⟩))⟩
  · change _<joint L (82+288*h)
    rw [←form]
    exact affordable_joint z L
  · change shortcutStep^[8] (82+288*h)=_
    rw [←form]
    exact lower z
  change shortcutStep^[30] (9*(82+288*h)-1)=_
  rw [←form]
  exact upper z

theorem free50_current (z L : ℕ) : Row314CommonRank.Paid (joint L) (2*(12978+131072*z)) := by
  apply Or.inl
  have eq : (82+288*(2*(12978+131072*z)))=82+576*(12978+131072*z) := by ring
  change OriginalPaidRayResidual.Merged (82+288*(2*(12978+131072*z)))
  rw [eq]
  exact free50 z

#print axioms affordable_joint
#print axioms paid_current
#print axioms free50_current
end CollatzConjecture.EvenWordShieldFloorTransfer
