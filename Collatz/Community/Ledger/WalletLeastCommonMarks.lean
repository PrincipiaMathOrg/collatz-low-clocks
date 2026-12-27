import Collatz.Community.Ledger.WalletExplicitMarks
import Collatz.Community.Ledger.WalletTwoOwnerMinimum
namespace CollatzConjecture.WalletLeastCommonMarks
open WalletOwnerSearchWindow (Eligible)
open WalletLeastCommonTariff (fee)
open Row314CommonRank (parent)
open OriginalPaidRayResidual (Merged)
open Row314CostedPointed (Discounted)
private theorem eligible_small : Eligible 28306 55 :=by
  refine ⟨by decide,WalletTwoOwnerMinimum.first.1,by decide,by decide,?_,?_⟩
  · rintro ⟨t,p⟩;rcases p with e|e|e|e|e|e <;> omega
  · exact WalletExplicitMarks.terminal_of (i:=87) (u:=0) (f:=5435931856)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem eligible_sharp : Eligible 256978 4015 := WalletExplicitMarks.sharp.1

abbrev test (s M : ℕ) := Discounted s (fee s M) (fun _=>True) (fun _=>True) (fun _=>False)

theorem witness {h c s M : ℕ} (room : M≤82*s) (eligible : Eligible c h) (miss : ¬Merged (parent h))
    (div : parent h∣M) : test s M c :=by
  obtain ⟨one,guard,branch,skip,six,used⟩:=eligible
  have pos : 0<c :=by have :=one.1;omega
  have lp : 0<ThreeRow224Closed.scale :=by decide
  refine ⟨one,h,guard,⟨Or.inr ⟨branch,True.intro⟩,skip,six,?_,by simp⟩,branch,used,?_⟩
  · exact fun paid=>miss ((WalletLeastCommonTariff.paid_iff room lp guard branch skip div).mp paid)
  · change Row314TariffBottom.weight _ _ _ (parent h) ≤ _
    rw [WalletLeastCommonTariff.at_owner _ guard branch skip div]
    exact WalletLeastCommonTariff.minimum room lp pos

theorem both : test 112269712 9206116322 28306 ∧ test 112269712 9206116322 256978 :=
  ⟨witness (by decide) eligible_small WalletTwoCycleWall.first (by decide +kernel),
   witness (by decide) eligible_sharp WalletTwoCycleWall.sharp (by decide +kernel)⟩

theorem separate : test 195 15922 28306 ∧ test 14103 1156402 256978 :=
  ⟨witness (by decide) eligible_small WalletTwoCycleWall.first (by decide +kernel),
   witness (by decide) eligible_sharp WalletTwoCycleWall.sharp (by decide +kernel)⟩

#print axioms both
#print axioms separate
end CollatzConjecture.WalletLeastCommonMarks
