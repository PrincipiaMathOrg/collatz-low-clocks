import Collatz.Community.Ledger.WalletTerminalSelection
import Collatz.Community.Ledger.Row314CostedPointed
namespace CollatzConjecture.WalletOriginalDiscountIdeal
open WalletTerminalIdeal (SmallFamily Pred)
open Row314CostedPointed (Discounted)
open Row314CompFiveLocate (pick pick_spec)
open Row314CommonRank (parent)

def AnyDiscount (c : ℕ) : Prop := ∃ s fee F Keep Extra,Discounted s fee F Keep Extra c

theorem original {Small} (I : SmallFamily Small) (single : ∀ a : ℕ,Small (fun x=>x=a))
    (roots : ∀ a b : ℕ,0<a → 0<b → Small (fun u=>∀ j,shortcutStep^[j] (a+b*u) ≠ shortcutStep^[j] (9*(a+b*u)-1))) :
    Small AnyDiscount :=by
  let owner (t : ℕ) := 2098+2304*t
  have inj : Function.Injective owner :=by intro x y eq;dsimp [owner] at eq;omega
  have bound := WalletTerminalSelection.selected I single (bad:=fun B=>∀ j,shortcutStep^[j] B ≠ shortcutStep^[j] (9*B-1))
    roots Row314CompFiveGraph.book (fun _ _ h=>Row314CompFiveData.header_bound h) pick owner inj (by
      intro t z hz
      obtain ⟨v,hv,header,address,_⟩ := pick_spec t
      obtain rfl := Option.some.inj (hz.symm.trans hv)
      exact ⟨header,address⟩)
  apply I.subset bound
  rintro c ⟨s,fee,F,Keep,Extra,_,h,_,res,rem,⟨z,picked,used,_⟩,_⟩
  refine ⟨h/8,z,picked,?_,used⟩
  have addr : parent h=owner (h/8) := Row314OwnTwoLift.compFive_parent rem
  intro j merge
  apply res.2.2.2.1
  exact Or.inl ⟨j,by simpa only [addr] using merge⟩
#print axioms original
end CollatzConjecture.WalletOriginalDiscountIdeal
