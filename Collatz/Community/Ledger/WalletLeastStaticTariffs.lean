import Collatz.Community.Ledger.WalletCalledSister
import Collatz.Community.Ledger.Row314BatchCrossedShield
namespace CollatzConjecture.WalletLeastStaticTariffs
open Row314FootRank (b729_409 b81_64)
open Row314IndependentOwnOne (replace243_71)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314JointCheap (book729_67)
open OriginalMarkedOwner (tariff)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
set_option maxRecDepth 36000
set_option maxHeartbeats 3000000

abbrev first (s:ℕ) := 174211419538+220150628352*s
abbrev nextUnit (s:ℕ) := 456942477106+463856467968*s

theorem shield (s:ℕ) : Shield (first s) :=by
  let w:=6481+8192*s
  let a:=5244850+3359232*w
  have dst : first s=41958802+26873856*w :=by unfold first w;omega
  have six : a%4608=946 :=by unfold a w;omega
  have one : first s%576=82 :=by unfold first;omega
  have old : Row314RebookedFootprints.Shield (first s) :=by
    apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨one,b729_409,.of729_409,by decide +kernel,b729_409[18]'(by decide +kernel),
       List.getElem_mem (by decide +kernel),?_⟩
    change first s%26873856=41958802%26873856
    rw [dst];simp
  have edge : Row314CarrySix.Edge a (first s) :=
    ⟨_,_,Row314CarrySix.Book.b729_409,b729_409[18]'(by decide +kernel),List.getElem_mem (by decide +kernel),w,rfl,dst⟩
  have cheap : Row314TwoFamilyIndependentOne.SixDonor a :=by
    refine ⟨six,replace243_71,Row314TwoFamilyIndependentOne.Used.breplace243_71,
      replace243_71[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),190+243*s,?_⟩
    change a=259647922+113246208*(190+243*s)
    unfold a w;omega
  exact .seed old (Or.inr ⟨_,Or.inl cheap,edge⟩)

theorem first_price (s:ℕ) : tariff (first s)=2^30*first s :=
  shield_stock (by unfold first;omega) (shield s)

theorem called (s:ℕ) : Row314FootCallerCheap.Called (nextUnit s) :=by
  let w:=125+128*s
  have foot: Row314FootRank.Foot (458578+419904*w) :=by
    refine ⟨b81_64,.of81_64,b81_64[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
    change (458578+419904*w)%663552=525970%663552
    unfold w;omega
  refine ⟨_,_,Row314FootCallerCheap.Paired.of729_67,book729_67[0]'(by decide +kernel),
    List.getElem_mem (by decide +kernel),w,foot,?_⟩
  change nextUnit s=3957645106+3623878656*w
  unfold nextUnit w;omega

theorem unit_price (s:ℕ) : tariff (nextUnit s)=nextUnit s :=
  WalletLastPivotRank.stock_floor (by unfold nextUnit;omega)
    (by unfold Row314OwnThreeFourFive.Raised nextUnit;omega) (.inl (.inl (called s)))

#print axioms first_price
#print axioms unit_price
end CollatzConjecture.WalletLeastStaticTariffs
