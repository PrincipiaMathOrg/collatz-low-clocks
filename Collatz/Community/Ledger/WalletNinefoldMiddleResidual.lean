import Collatz.Community.Ledger.WalletNinefoldMiddleProtection
import Collatz.Community.Ledger.WalletNativeNinefold
import Collatz.Community.Ledger.WalletNativeOwnerBound
import Collatz.Community.Ledger.OriginalNoExceptionalSelector
namespace CollatzConjecture.WalletNinefoldMiddleResidual
open WalletNinefoldMiddleBook (Chart charts hard easy phases)
open WalletRawOwnerShapes (Line remaining)
open WalletNativeNinefold (sample)
open Row314CommonRank (parent Guard)
open OriginalMarkedOwner (Mark)
open Row314TwoFamilyIndependentPointed (Keep)
open Row314GraphModularAvoid (In)
open AffineMergeChecker (Aff)
private theorem listed : remaining.all (fun w=>decide (w.index∈OriginalNativeOwnerTable.exceptions) ||
    charts.any (fun e=>decide (w.a=e.o.a ∧ w.s=e.o.s ∧ w.b=e.g.a ∧ w.m=e.g.s)))=true :=by decide +kernel
private theorem free : easy.all (fun e=>decide ((0,1)∈phases e))=true :=by decide +kernel
private theorem addr {e : Chart} (mem : e∈charts) (t : ℕ) (keep : Keep (e.o.eval t)) :
    ∃ r∈phases e,In r t :=by
  rcases List.mem_append.mp mem with hh|hh
  · exact WalletNinefoldMiddleProtection.trace hh t keep
  · exact ⟨(0,1),of_decide_eq_true (List.all_eq_true.mp free _ hh),show t%1=0 from Nat.mod_one t⟩
private theorem inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) :=
  (reachesOne_iff_shortcut x).trans ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut _).symm)

/-- Under the original strict smaller-input premise, the middle state 3m
also converges, except possibly on a single explicit b243_126[15] chart.
Every alternative retains the original selector and transaction. -/
theorem witness {extra : ℕ→Prop} {c : ℕ} (mark : Mark extra c)
    (clear : ∀ n,0<n → n<c → ReachesOne n) :
    ∃ h z,Guard h ∧ Row314CostedPointed.Residual Row314FootRank.high
      Row314TwoFamilyIndependentPointed.fee Row314TwoFamilyIndependentFootprints.Shield Keep extra h ∧
      Row314CostedPointed.terminal h c ∧ h%8=7 ∧
      Row314CompFiveLocate.pick (h/8)=some z ∧ ReachesOne (sample h) ∧ ¬ReachesOne (9*sample h) ∧
      (ReachesOne (3*sample h) ∨ ∃ u,z.index=398 ∧ z.parameter=2819+262144*u ∧
        parent h=227283517234+21134460321792*u ∧ c=50507448274+4696546738176*u) :=by
  obtain ⟨h,z,w,guard,res,bad,used,five,pick,mem,wi,owner,gate⟩:=WalletNativeOwnerBound.fourteen mark clear
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp listed w mem) with no|line
  · exact False.elim (OriginalNoExceptionalSelector.selected (h/8) z pick (by rw [←wi];exact of_decide_eq_true no))
  obtain ⟨e,inside,test⟩:=List.any_eq_true.mp line
  obtain ⟨oa,os,ga,gs⟩:=of_decide_eq_true test
  rw [oa,os] at owner;rw [ga,gs] at gate
  change parent h=e.o.eval z.parameter at owner
  change c=e.g.eval z.parameter at gate
  have keep : Keep (parent h) :=by
    rcases res.1 with ⟨even,_⟩|⟨_,kept⟩
    · omega
    · exact kept
  have own : parent h=2098+2304*(h/8) :=by unfold parent;omega
  obtain ⟨l,r⟩:=WalletNinefoldOwner.physical inv (h/8)
  have base:=WalletMonotoneBatches.actual used five
  rw [own] at base bad
  have low : ReachesOne (sample h) :=clear _ (by unfold sample;omega) (WalletNinefoldOwner.bound base).2
  have high : ¬ReachesOne (9*sample h) :=fun pay=>bad.elim (fun no=>no (l.mpr low)) (fun no=>no (r.mpr pay))
  refine ⟨h,z,guard,res,used,five,pick,low,high,?_⟩
  rw [owner] at keep
  obtain ⟨p,bk,hit⟩:=addr inside z.parameter keep
  have size:=WalletNinefoldMiddleBook.sample inside z.parameter
  rw [←owner,own] at size
  have same : e.m.eval z.parameter=sample h :=by unfold sample;omega
  rcases WalletNinefoldMiddleBook.receipt inside bk z.parameter hit with ⟨ea,es,ba,bs,modu⟩|⟨k,y,ks,yp,pr,label⟩
  · have idx : w.index=398 :=by
      have ok : remaining.all (fun f=>decide (f.a≠11317042 ∨ f.index=398))=true :=by decide +kernel
      rcases of_decide_eq_true (List.all_eq_true.mp ok w mem) with no|yes
      · exact False.elim (no (oa.trans ea))
      · exact yes
    have eq:=Nat.mod_add_div z.parameter 262144
    dsimp only [Aff.eval] at owner gate
    rw [ea,es] at owner;rw [ba,bs] at gate
    exact Or.inr ⟨z.parameter/262144,wi ▸ idx,by omega,by omega,by omega⟩
  · rw [←gate] at pr
    have pos:=(label ReachesOne inv).mpr (clear y yp pr)
    rw [same] at pos
    rcases ks with rfl|rfl
    · exact Or.inl pos
    · exact False.elim (high pos)
theorem surface {extra : ℕ→Prop} {c : ℕ} (mark : Mark extra c)
    (clear : ∀ n,0<n → n<c → ReachesOne n) :
    ∃ h z,Guard h ∧ Row314CostedPointed.terminal h c ∧ h%8=7 ∧
      Row314CompFiveLocate.pick (h/8)=some z ∧ ReachesOne (sample h) ∧ ¬ReachesOne (9*sample h) ∧
      (ReachesOne (3*sample h) ∨ ∃ u,z.index=398 ∧ z.parameter=2819+262144*u ∧
        parent h=227283517234+21134460321792*u ∧ c=50507448274+4696546738176*u) :=by
  obtain ⟨h,z,g,_,t,f,p,lo,hi,alternatives⟩:=witness mark clear
  exact ⟨h,z,g,t,f,p,lo,hi,alternatives⟩
#print axioms witness
#print axioms surface
end CollatzConjecture.WalletNinefoldMiddleResidual
