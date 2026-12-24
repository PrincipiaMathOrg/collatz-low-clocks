import Collatz.Community.Ledger.OriginalSmallH2Floor
import Collatz.Community.Ledger.OriginalOwnerSmallPin
namespace CollatzConjecture.OriginalAllH2Owners
open Row314CommonRank (parent Guard Paid)
open Row314CostedPointed (Residual terminal)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open OriginalMarkedOwner (Mark tariff)
open OriginalSmallTariffAnchor (point)

theorem affordable {h : ℕ} (guard : Guard h) (five : h%8=7) (unpaid : ¬Paid tariff h) :
    tariff point<tariff (parent h) :=by
  by_cases more : point<parent h
  · rw [OriginalSmallTariffAnchor.price]
    exact more.trans_le (OriginalMarkedOwner.physical guard)
  let t:=h/8
  have eq : parent h=2098+2304*t :=by unfold parent t;omega
  have weak : 2098+2304*t≤1460530 :=by change ¬1460530<parent h at more;omega
  by_cases edge : t=633
  · exfalso
    apply unpaid
    apply Or.inl
    rw [eq,edge]
    exact OriginalSmallTariffAnchor.merged
  rw [eq]
  exact OriginalSmallH2Floor.cheap (by omega)

theorem owner {extra : ℕ→Prop} {b : ℕ} (mark : Mark extra b) :
    ∃ h,Guard h ∧ Residual Row314FootRank.high fee Shield Keep extra h ∧ h%8=7 ∧ terminal h b ∧
      tariff point<tariff (parent h) ∧ (¬ReachesOne (parent h) ∨ ¬ReachesOne (9*parent h-1)) :=by
  classical
  obtain ⟨_,h,g,res,five,site,_⟩:=mark
  have unpaid:=res.2.2.2.1
  have cheap:=affordable g five unpaid
  refine ⟨h,g,res,five,site,cheap,?_⟩
  by_contra! both
  obtain ⟨i,lo⟩:=(reachesOne_iff_shortcut _).mp both.1
  obtain ⟨j,hi⟩:=(reachesOne_iff_shortcut _).mp both.2
  exact unpaid (.inr (.inr (.inl ⟨point,by decide,by decide,cheap,
    ⟨i,46,lo.trans OriginalSmallTariffAnchor.low.symm⟩,⟨j,130,hi.trans OriginalSmallTariffAnchor.high.symm⟩⟩)))
#print axioms affordable
#print axioms owner
end CollatzConjecture.OriginalAllH2Owners
