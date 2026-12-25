import Collatz.Community.Ledger.OriginalMiddleShieldArithmetic
import Collatz.Community.Ledger.OriginalMiddleOwnerTariff
import Collatz.Community.Ledger.Row314BatchCrossedShield
namespace CollatzConjecture.OriginalMiddleShieldDonor
open ThreeHeightSixGateCertificates (value)
open OriginalMiddleShieldArithmetic (t b d)
open OriginalMarkedOwner (tariff)
open Row314FootRank (b2187_2019)
open Row314IndependentOwnOne (replace729_547)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314CommonRank (parent Paid)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
set_option maxRecDepth 40000
set_option maxHeartbeats 40000000

def idx (q : ℕ) := 22614+31104*q
def source (q : ℕ) := 227916399538+313456656384*q
theorem shield (q : ℕ) : Shield (value d q) := by
  have g : value d q=20909157778+10871635968*idx q :=by change _=_;unfold d value idx;ring
  have p : source q=19382194+10077696*idx q :=by unfold source idx;ring
  have one : value d q%576=82 :=by change (245872084938130+338151365148672*q)%576=82;omega
  have six : source q%4608=946 :=by unfold source;omega
  have old : Row314RebookedFootprints.Shield (value d q) := by
    apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨one,b2187_2019,.of2187_2019,by decide +kernel,b2187_2019[4]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change value d q%10871635968=20909157778%10871635968
    rw [g];simp
  have edge : Row314CarrySix.Edge (source q) (value d q) :=
    ⟨_,_,Row314CarrySix.Book.b2187_2019,b2187_2019[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),idx q,p,g⟩
  have cheap : Row314TwoFamilyIndependentOne.SixDonor (source q) :=by
    refine ⟨six,replace729_547,Row314TwoFamilyIndependentOne.Used.breplace729_547,
      replace729_547[30]'(by decide +kernel),List.getElem_mem (by decide +kernel),128804+177147*q,?_⟩
    change source q=1328050+1769472*(128804+177147*q)
    unfold source;ring
  exact .seed old (Or.inr ⟨source q,Or.inl cheap,edge⟩)

theorem price (q : ℕ) : tariff (value d q)=2^30*value d q :=
  shield_stock (by change (245872084938130+338151365148672*q)%576=82;omega) (shield q)

#print axioms shield
#print axioms price
end CollatzConjecture.OriginalMiddleShieldDonor
