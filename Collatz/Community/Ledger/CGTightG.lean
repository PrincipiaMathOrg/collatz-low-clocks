import Collatz.Community.Ledger.CGTightFoot
/-! Tight (Floor127/Keep) certificate for row G of the 71 pure
binary-slope helper forms (notes n-2d3dd0019b, n-43c0fecfba).
Row G has h = 127 + 288*u, so its buyer is the Floor127 donor
image parent (127 + 288*u) whose source parent (226 + 512*u)
is exactly `CGTightFoot.srcG`, already certified Foot there.
Hence Tight now holds on all rows C-G, and Residual/Discounted
on G follow from only not-Extra, not-Paid, terminal and cost
inputs. Not-Extra, terminal, cost and necessity remain open. -/
namespace CollatzConjecture.CGTightG

def uG (t : ℕ) : ℕ :=
  28306694029608283050211922 + 37222117757783367349174272 * t

theorem hG_eq (t : ℕ) :
    CGWholeClassMergers.hG t = 127 + 288 * uG t := by
  unfold CGWholeClassMergers.hG uG
  ring

theorem parent_hG_eq (t : ℕ) :
    Row314CommonRank.parent (CGWholeClassMergers.hG t) =
      Row314JointPrice.parent (127 + 288 * uG t) := by
  unfold Row314CommonRank.parent Row314JointPrice.parent CGWholeClassMergers.hG uG
  ring

theorem srcG_eq_joint (t : ℕ) :
    CGTightFoot.srcG t = Row314JointPrice.parent (226 + 512 * uG t) := by
  unfold CGTightFoot.srcG Row314JointPrice.parent uG
  ring

theorem srcG_eq_strat (t : ℕ) :
    CGTightFoot.srcG t = Row314StratifiedPrice.parent (226 + 512 * uG t) := by
  unfold CGTightFoot.srcG Row314StratifiedPrice.parent Row314JointPrice.parent uG
  ring

theorem keep_G (t : ℕ) :
    Row314TwoFamilyIndependentPointed.Keep
      (Row314CommonRank.parent (CGWholeClassMergers.hG t)) := by
  refine Or.inr (Or.inl ⟨uG t, parent_hG_eq t, ?_⟩)
  rw [← srcG_eq_joint t]
  exact CGTightFoot.foot_srcG t

theorem floor_G (t : ℕ) :
    Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors
      (Row314CommonRank.parent (CGWholeClassMergers.hG t)) := by
  refine Or.inr (Or.inl ⟨uG t, parent_hG_eq t, ?_⟩)
  rw [← srcG_eq_strat t]
  exact CGTightFoot.foot_srcG t

theorem tight_G (t : ℕ) :
    Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep (CGWholeClassMergers.hG t) :=
  Or.inr ⟨(CGRowArithmetic.row_G t).2.2.2.1, keep_G t⟩

theorem tight_all (t : ℕ) :
    Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
        Row314TwoFamilyIndependentPointed.Keep (CGWholeClassMergers.hC t) ∧
    Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
        Row314TwoFamilyIndependentPointed.Keep (CGWholeClassMergers.hD t) ∧
    Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
        Row314TwoFamilyIndependentPointed.Keep (CGWholeClassMergers.hE t) ∧
    Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
        Row314TwoFamilyIndependentPointed.Keep (CGWholeClassMergers.hF t) ∧
    Row314TariffBottom.Tight Row314TwoFamilyIndependentFootprints.Shield
        Row314TwoFamilyIndependentPointed.Keep (CGWholeClassMergers.hG t) :=
  ⟨CGTightFoot.tight_C t, CGTightFoot.tight_D t, CGTightFoot.tight_E t,
    CGTightFoot.tight_F t, tight_G t⟩

theorem residual_G (t : ℕ)
    (extra : ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hG t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hG t)) :
    Row314BatchPointed.Residual (CGWholeClassMergers.hG t) :=
  CGResidualArithmetic.residual_G t (tight_G t) extra unpaid

theorem discounted_G (t : ℕ)
    (extra : ¬ Row314BatchPointed.Extra (CGWholeClassMergers.hG t))
    (unpaid : ¬ Row314CommonRank.Paid
      (Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee) (CGWholeClassMergers.hG t))
    (term : Row314CostedPointed.terminal (CGWholeClassMergers.hG t)
      (CGRowArithmetic.cG t))
    (cost : Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee
        (Row314CommonRank.parent (CGWholeClassMergers.hG t)) ≤
      Row314CostedPointed.oldWeight Row314FootRank.high
        Row314TwoFamilyIndependentPointed.fee (CGRowArithmetic.cG t)) :
    Row314BatchPointed.Discounted (CGRowArithmetic.cG t) :=
  CGResidualArithmetic.discounted_G t (tight_G t) extra unpaid term cost

#print axioms keep_G
#print axioms tight_G
#print axioms tight_all
#print axioms discounted_G
end CollatzConjecture.CGTightG
