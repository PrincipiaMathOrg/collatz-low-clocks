import Collatz.Community.Ledger.WalletOriginalDiscountIdeal
import Collatz.Community.Ledger.WalletHollowParents
import Collatz.Community.Ledger.WalletHollowSingleton
namespace CollatzConjecture.WalletUnmarkedMenu
open WalletHollowSets (Hollow)
open WalletOriginalDiscountIdeal (AnyDiscount)
open Row314CostedPointed (weight oldWeight K Discounted)

theorem unmarked : Hollow AnyDiscount :=by
  apply WalletOriginalDiscountIdeal.original
  · exact ⟨Hollow.subset,fun d r=>⟨d,r,le_rfl,.rfl,by simp⟩,Hollow.union,Hollow.image_any⟩
  · exact Hollow.singleton
  · exact WalletHollowParents.parent

theorem any_menu (forms : List (ℕ×ℕ)) (hp : ∀ f ∈ forms,0<f.2) (d r : ℕ) :
    ∃ e v,d ≤ e ∧ v ≡ r [MOD 2^d] ∧
      ∀ t,t ≡ v [MOD 2^e] → ∀ f ∈ forms,∀ s fee F Keep Extra,
        weight s fee F Keep Extra (f.1+f.2*t)=K*oldWeight s fee (f.1+f.2*t) :=by
  classical
  obtain ⟨e,v,de,vr,avoid⟩ := WalletHollowParents.simultaneous unmarked forms hp d r
  refine ⟨e,v,de,vr,?_⟩
  intro t close f hf s fee F Keep Extra
  have miss : ¬Discounted s fee F Keep Extra (f.1+f.2*t) :=
    fun hit=>avoid t close ⟨f,hf,s,fee,F,Keep,Extra,hit⟩
  exact Row314CostlyTerminalLift.at_retained miss
#print axioms unmarked
#print axioms any_menu
end CollatzConjecture.WalletUnmarkedMenu
