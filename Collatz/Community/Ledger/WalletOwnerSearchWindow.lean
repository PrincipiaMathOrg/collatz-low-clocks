import Collatz.Community.Ledger.WalletDiscountNormalForm
import Collatz.Community.Ledger.WalletFiniteOwnerClock
namespace CollatzConjecture.WalletOwnerSearchWindow
open Row314CommonRank (Guard parent)
open WalletOriginalDiscountIdeal (AnyDiscount)
open WalletFiniteOwnerClock (AtClock)
open OriginalPaidRayResidual (Merged)
open Row314CostedPointed (terminal)

def Eligible (c h : ℕ) := Row314OwnTwoLift.OwnOne c ∧ Guard h ∧ h%8=7 ∧ h%32768≠20871 ∧
  ¬Row314CompSixCuts.Six h ∧ terminal h c

theorem characterized (c : ℕ) : AnyDiscount c ↔ ∃ h,Eligible c h ∧ ¬Merged (parent h) :=by
  rw [WalletDiscountNormalForm.exact]
  constructor
  · rintro ⟨one,h,guard,branch,rem,six,never,used⟩
    exact ⟨h,⟨one,guard,branch,rem,six,used⟩,never⟩
  · rintro ⟨h,⟨one,guard,branch,rem,six,used⟩,never⟩
    exact ⟨one,h,guard,branch,rem,six,never,used⟩

theorem search (c D : ℕ) (bound : ∀ h,Eligible c h → h < D) :
    ¬AnyDiscount c ↔ ∃ J,∀ h,h < D → Eligible c h → AtClock J (parent h) :=by
  classical
  rw [←WalletFiniteOwnerClock.common,characterized]
  constructor
  · intro no h _ eligible
    exact Classical.byContradiction (fun fail=>no ⟨h,eligible,fail⟩)
  · rintro all ⟨h,eligible,fail⟩
    exact fail (all h (bound h eligible) eligible)

theorem near (q : ℕ) (radius : ∀ h,Eligible (82+576*q) h → 2*parent h ≤ 9*(82+576*q)+2) :
    ¬AnyDiscount (82+576*q) ↔ ∃ J,∀ h,h ≤ 9*q+1 → Eligible (82+576*q) h → AtClock J (parent h) :=by
  have bd (h : ℕ) (hg : Eligible (82+576*q) h) : h < 9*q+2 :=by
    have cmp := radius h hg
    unfold parent at cmp;omega
  simpa only [Nat.lt_succ_iff] using search (82+576*q) (9*q+1+1) bd

#print axioms characterized
#print axioms search
#print axioms near
end CollatzConjecture.WalletOwnerSearchWindow
