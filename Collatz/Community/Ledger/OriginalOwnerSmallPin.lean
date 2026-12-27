import Collatz.Community.Ledger.OriginalSmallTariffAnchor
namespace CollatzConjecture.OriginalOwnerSmallPin
open Row314CommonRank (Guard parent Paid)
open Row314CostedPointed (Residual terminal cap)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open OriginalSmallTariffAnchor (point)
open OriginalMarkedOwner (Mark tariff)

theorem miss {h : ℕ} (guard : Guard h) (unpaid : ¬Paid tariff h) (size : point<parent h) :
    ¬ReachesOne (parent h) ∨ ¬ReachesOne (9*parent h-1) := by
  classical
  by_contra! both
  have cheap : tariff point<tariff (parent h) := by
    rw [OriginalSmallTariffAnchor.price];exact size.trans_le (OriginalMarkedOwner.physical guard)
  obtain ⟨i,lo⟩:=(reachesOne_iff_shortcut _).mp both.1
  obtain ⟨j,hi⟩:=(reachesOne_iff_shortcut _).mp both.2
  exact unpaid (.inr (.inr (.inl ⟨point,by decide,by decide,cheap,
    ⟨i,46,lo.trans OriginalSmallTariffAnchor.low.symm⟩,⟨j,130,hi.trans OriginalSmallTariffAnchor.high.symm⟩⟩)))
theorem owner {extra : ℕ→Prop} {b : ℕ} (marked : Mark extra b) (size : cap*point<b) :
    ∃ h,Guard h ∧ Residual Row314FootRank.high fee Shield Keep extra h ∧ h%8=7 ∧ terminal h b ∧
      point<parent h ∧ (¬ReachesOne (parent h) ∨ ¬ReachesOne (9*parent h-1)) := by
  obtain ⟨_,h,g,unpaid,five,site,_⟩:=marked
  obtain ⟨z,sel,used,bound⟩:=site
  obtain ⟨w,selw,_,_,money⟩:=Row314CompFiveLocate.pick_spec (h/8)
  have eq : z=w:=Option.some.inj (sel.symm.trans selw)
  subst w
  have sc : b≤cap*parent h := bound.trans (Nat.mul_le_mul_right _ money)
  have more : point<parent h := by
    by_contra! low
    exact (size.trans_le sc).not_ge (Nat.mul_le_mul_left _ low)
  exact ⟨h,g,unpaid,five,⟨z,sel,used,bound⟩,more,miss g unpaid.2.2.2.1 more⟩
#print axioms owner
end CollatzConjecture.OriginalOwnerSmallPin
