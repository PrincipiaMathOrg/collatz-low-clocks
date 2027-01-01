import Collatz.Community.Ledger.WalletNinefoldOwner
import Collatz.Community.Ledger.WalletNativeRadius
import Collatz.Community.Ledger.OriginalAllH2Owners
namespace CollatzConjecture.WalletNativeNinefold
open Row314CommonRank (parent Guard)
open OriginalMarkedOwner (Mark)
def sample (h : ℕ) :=295+324*(h/8)
private theorem inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) :=
  (reachesOne_iff_shortcut x).trans ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut _).symm)

/-- Every actual native mark has the exact same selected caller throughout.
The smaller homogeneous port lies well below terminal c. -/
theorem dichotomy {extra : ℕ→Prop} {c : ℕ} (mark : Mark extra c) :
    ∃ h,Guard h ∧ h%8=7 ∧ Row314CostedPointed.terminal h c ∧
      0<sample h ∧ 128*sample h≤81*c+14 ∧ sample h<c ∧
      (¬ReachesOne (sample h) ∨ ¬ReachesOne (9*sample h)) :=by
  obtain ⟨h,gd,_,five,used,_,bad⟩:=OriginalAllH2Owners.owner mark
  have owner : parent h=2098+2304*(h/8) :=by unfold parent;omega
  have edge:=WalletMonotoneBatches.actual used five
  rw [owner] at bad edge
  obtain ⟨size,strict⟩:=WalletNinefoldOwner.bound edge
  obtain ⟨lo,hi⟩:=WalletNinefoldOwner.physical inv (h/8)
  refine ⟨h,gd,five,used,by unfold sample;omega,size,strict,?_⟩
  exact bad.imp (fun no ok=>no (lo.mpr ok)) (fun no ok=>no (hi.mpr ok))

theorem exact_break {extra : ℕ→Prop} {c : ℕ} (mark : Mark extra c)
    (below : ∀ n,0<n → n<c → ReachesOne n) :
    ∃ h,Guard h ∧ h%8=7 ∧ Row314CostedPointed.terminal h c ∧
      0<sample h ∧ 128*sample h≤81*c+14 ∧ sample h<c ∧
      ReachesOne (sample h) ∧ ¬ReachesOne (9*sample h) :=by
  obtain ⟨h,g,f,u,p,l,s,fail⟩:=dichotomy mark
  have low:=below _ p s
  exact ⟨h,g,f,u,p,l,s,low,fail.resolve_left (not_not.mpr low)⟩

/-- A one-sided homogeneous transfer on this single ternary progression
would force a smaller nonterminating integer below every native mark. -/
theorem descent {extra : ℕ→Prop} {c : ℕ} (mark : Mark extra c)
    (transfer : ∀ v,ReachesOne (295+324*v) → ReachesOne (9*(295+324*v))) :
    ∃ m,0 < m ∧ 128*m≤81*c+14 ∧ m < c ∧ ¬ReachesOne m :=by
  obtain ⟨h,_,_,_,p,l,s,fail⟩:=dichotomy mark
  exact ⟨sample h,p,l,s,fun ok=>fail.elim (fun no=>no ok) (fun no=>no (transfer (h/8) ok))⟩
#print axioms dichotomy
#print axioms exact_break
#print axioms descent
end CollatzConjecture.WalletNativeNinefold
