import Collatz.Community.Ledger.OriginalAllH2Owners
import Collatz.Community.Ledger.OriginalSmallOwnerClocks
namespace CollatzConjecture.OriginalSmallOwnerExclusion
open Row314CommonRank (parent Paid)
open OriginalMarkedOwner (tariff)
open OriginalSmallTariffAnchor (point)
theorem gt {h : ℕ} (five : h%8=7) (unpaid : ¬Paid tariff h) : point<parent h :=by
  by_contra! small
  let t:=h/8
  have eq : parent h=2098+2304*t :=by unfold parent t;omega
  rw [eq] at small
  have tsmall : t<634 :=by change 2098+2304*t≤1460530 at small;omega
  by_cases edge : t=633
  · have p : parent h=point :=by rw [eq,edge];rfl
    apply unpaid
    apply Or.inl
    rw [p]
    exact OriginalSmallTariffAnchor.merged
  have money:=OriginalSmallH2Floor.cheap (t:=t) (by omega)
  obtain ⟨l,r⟩:=OriginalSmallOwnerClocks.paid tsmall
  change ReachesOne (2098+2304*t) at l
  change ReachesOne (9*(2098+2304*t)-1) at r
  rw [←eq] at money l r
  obtain ⟨i,lo⟩:=(reachesOne_iff_shortcut _).mp l
  obtain ⟨j,hi⟩:=(reachesOne_iff_shortcut _).mp r
  exact unpaid (.inr (.inr (.inl ⟨point,by decide,by decide,money,
    ⟨i,46,lo.trans OriginalSmallTariffAnchor.low.symm⟩,⟨j,130,hi.trans OriginalSmallTariffAnchor.high.symm⟩⟩)))

#print axioms gt
end CollatzConjecture.OriginalSmallOwnerExclusion
