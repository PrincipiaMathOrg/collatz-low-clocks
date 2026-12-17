import Collatz.Community.Ledger.WalletOriginalDiscountIdeal
import Collatz.Community.Ledger.WalletZeroPrice
namespace CollatzConjecture.WalletDiscountNormalForm
open WalletOriginalDiscountIdeal (AnyDiscount)
open Row314CostedPointed (Discounted Residual terminal oldWeight)
open Row314CommonRank (parent Guard)
open Row314OwnTwoLift (OwnOne)
open OriginalPaidRayResidual (Merged)

/-- The structural envelope for an unrestricted existential tariff. -/
def Exposed (c : ℕ) := OwnOne c ∧ ∃ h,Guard h ∧ h%8=7 ∧ h%32768≠20871 ∧
  ¬Row314CompSixCuts.Six h ∧ ¬Merged (parent h) ∧ terminal h c

theorem exposed {c : ℕ} (hit : AnyDiscount c) : Exposed c :=by
  obtain ⟨s,fee,F,K,X,one,h,g,res,branch,terminalHit,_⟩ := hit
  exact ⟨one,h,g,branch,res.2.1,res.2.2.1,fun merge=>res.2.2.2.1 (Or.inl merge),terminalHit⟩

theorem zero {c : ℕ} (hit : Exposed c) :
    Discounted 0 (fun _=>0) (fun _=>True) (fun _=>True) (fun _=>False) c :=by
  obtain ⟨one,h,g,branch,spec,six,never,term⟩ := hit
  have w : oldWeight 0 (fun _=>0) = (fun _=>0) := funext (WalletZeroPrice.bottom _)
  refine ⟨one,h,g,⟨Or.inr ⟨branch,True.intro⟩,spec,six,?_,by simp⟩,branch,term,?_⟩
  · rw [w,WalletZeroPrice.paid (show 0<h by omega)];exact never
  · rw [w]

theorem exact (c : ℕ) : AnyDiscount c ↔ Exposed c :=
  ⟨exposed,fun h=>⟨0,fun _=>0,fun _=>True,fun _=>True,fun _=>False,zero h⟩⟩

theorem single_test (c : ℕ) : AnyDiscount c ↔
    Discounted 0 (fun _=>0) (fun _=>True) (fun _=>True) (fun _=>False) c :=
  ⟨fun h=>zero (exposed h),fun h=>⟨0,fun _=>0,fun _=>True,fun _=>True,fun _=>False,h⟩⟩

#print axioms exact
#print axioms single_test
end CollatzConjecture.WalletDiscountNormalForm
