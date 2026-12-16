import Collatz.Community.Ledger.WalletNativeRadius
import Collatz.Community.Ledger.WalletOwnerRationalCap
import Collatz.Community.Ledger.WalletRawSeven
namespace CollatzConjecture.WalletNativeOwnerBound
open Row314CommonRank (parent)
open OriginalMarkedOwner (Mark)
/-- A genuine discounted original terminal forces a positive nonterminating
input within the explicit physical range, uniformly in the extra guard. -/
theorem actual {extra : ℕ→Prop} {c : ℕ} (mark : Mark extra c) :
    ∃ n,0<n ∧ 128*n≤729*c+126 ∧ n<6*c ∧ ¬ReachesOne n :=by
  obtain ⟨h,_,_,five,used,_,bad⟩:=OriginalAllH2Owners.owner mark
  let v:=h/8
  have eq : parent h=WalletOwnerRationalCap.owner.eval v :=by dsimp [parent,WalletOwnerRationalCap.owner,AffineMergeChecker.Aff.eval,v];omega
  have radius:=WalletMonotoneBatches.actual used five
  obtain ⟨l,r,sharp,small⟩:=WalletOwnerRationalCap.formula v
  rw [eq] at bad radius
  have row:=mark.1.1
  rcases bad with low|high
  · refine ⟨WalletOwnerRationalCap.lower.eval v,by dsimp [WalletOwnerRationalCap.lower,AffineMergeChecker.Aff.eval];omega,by omega,by omega,fun a=>low (l.mpr a)⟩
  · refine ⟨WalletOwnerRationalCap.upper.eval v,by dsimp [WalletOwnerRationalCap.upper,AffineMergeChecker.Aff.eval];omega,by omega,by omega,fun a=>high (r.mpr a)⟩

private theorem positive_lower (v : ℕ) : 0<WalletOwnerRationalCap.lower.eval v :=by
  dsimp [WalletOwnerRationalCap.lower,AffineMergeChecker.Aff.eval];omega
private theorem positive_upper (v : ℕ) : 0<WalletOwnerRationalCap.upper.eval v :=by
  dsimp [WalletOwnerRationalCap.upper,AffineMergeChecker.Aff.eval];omega

/-- At any marked original call, either the selected node uses a primitive
edge directly or a genuine failing input lies below c/29. -/
theorem direct_or_small {extra : ℕ→Prop} {c : ℕ} (mark : Mark extra c) :
    (∃ h z,Row314CostedPointed.terminal h c ∧ h%8=7 ∧
      Row314CompFiveLocate.pick (h/8)=some z ∧
      WalletNestedGrowth.Direct Row314CompFiveGraph.book z.index z.parameter c) ∨
    ∃ n,0<n ∧ 29*n<c ∧ ¬ReachesOne n :=by
  obtain ⟨h,_,_,five,used,_,bad⟩:=OriginalAllH2Owners.owner mark
  rcases WalletMonotoneBatches.direct_or_growth used five with ⟨z,pick,direct⟩|growth
  · exact Or.inl ⟨h,z,used,five,pick,direct⟩
  · right
    let v:=h/8
    have eq : parent h=WalletOwnerRationalCap.owner.eval v :=by
      dsimp [parent,WalletOwnerRationalCap.owner,AffineMergeChecker.Aff.eval,v];omega
    obtain ⟨l,r,scale,small⟩:=WalletOwnerRationalCap.formula v
    rw [eq] at bad growth
    rcases bad with low|high
    · exact ⟨_,positive_lower v,by omega,fun hit=>low (l.mpr hit)⟩
    · exact ⟨_,positive_upper v,by omega,fun hit=>high (r.mpr hit)⟩

/-- If all smaller positive inputs converge, this native terminal can only
belong to one of fourteen explicit primitive edges, with the original
selector, parameter and owner all preserved. -/
theorem fourteen {extra : ℕ→Prop} {c : ℕ} (mark : Mark extra c)
    (clear : ∀ n,0<n → n<c → ReachesOne n) :
    ∃ h z w, Row314CommonRank.Guard h ∧ Row314CostedPointed.Residual Row314FootRank.high
      Row314TwoFamilyIndependentPointed.fee Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep extra h ∧ (¬ReachesOne (parent h) ∨ ¬ReachesOne (9*parent h-1)) ∧
      Row314CostedPointed.terminal h c ∧ h%8=7 ∧
      Row314CompFiveLocate.pick (h/8)=some z ∧ w∈WalletRawOwnerShapes.remaining ∧
      w.index=z.index ∧ parent h=w.a+w.s*z.parameter ∧ c=w.b+w.m*z.parameter :=by
  obtain ⟨h,guard,res,five,used,_,bad⟩:=OriginalAllH2Owners.owner mark
  let v:=h/8
  have eq : parent h=WalletOwnerRationalCap.owner.eval v :=by
    dsimp [parent,WalletOwnerRationalCap.owner,AffineMergeChecker.Aff.eval,v];omega
  obtain ⟨l,r,scale,small⟩:=WalletOwnerRationalCap.formula v
  have cost : 64*c+18≤81*parent h :=by
    by_contra! less
    rw [eq] at less bad
    exact bad.elim (fun low=>low (l.mpr (clear _ (positive_lower v) (by omega))))
      (fun high=>high (r.mpr (clear _ (positive_upper v) (by omega))))
  obtain ⟨z,w,pick,hit,idx,owner,term⟩:=WalletMonotoneBatches.raw_shape used five cost
  rcases List.mem_append.mp hit with left|right
  · exact ⟨h,z,w,guard,res,bad,used,five,pick,left,idx,owner,term⟩
  · obtain ⟨a,b,pa,sa,pb,sb,all⟩:=WalletRawSeven.seven right z.parameter
    have inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) :=
      (reachesOne_iff_shortcut x).trans ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut _).symm)
    have arms:=all ReachesOne inv
    rw [owner] at bad
    rw [←term] at sa sb
    exact False.elim (bad.elim (fun no=>no (arms.1.mpr (clear a pa sa)))
      (fun no=>no (arms.2.mpr (clear b pb sb))))
#print axioms direct_or_small
#print axioms fourteen

#print axioms actual
end CollatzConjecture.WalletNativeOwnerBound
