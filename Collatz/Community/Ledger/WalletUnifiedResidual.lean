import Collatz.Community.Ledger.WalletQuoteUnion
import Collatz.Community.Ledger.WalletNativeAffordable
import Collatz.Community.Ledger.WalletUniformScale
import Collatz.Community.Ledger.WalletClockPaddingTickets
namespace CollatzConjecture.WalletUnifiedResidual
open WalletSelectiveQuote (W)
open WalletFiveEqualRank (Q)
open TriplingNineStackedThree (Bottom rank)
open PairedWalk (Sparse)
def mark (J : ℕ→ℕ) := WalletQuoteUnion.mark (WalletUniformScale.mark J) (WalletNativeAffordable.cheap J)
def quote (J : ℕ→ℕ) := WalletQuoteUnion.quote (WalletUniformScale.mark J) WalletUniformScale.quote WalletNativeAffordable.quote
def V (J : ℕ→ℕ) := W (mark J) (quote J)
theorem program (J : ℕ→ℕ) : WalletSelectiveQuote.Program (mark J) (quote J) :=
  WalletQuoteUnion.add (WalletUniformScale.program J) (WalletNativeAffordable.program J)
    (by intro c _ _;unfold WalletUniformScale.quote WalletNativeAffordable.quote;omega)

private theorem size (c : ℕ) : c≤rank c :=by
  open TriplingNineStackedThree in
    by_cases h : Free c
    · rw [rank,ite_eq_left h]
      apply Nat.le_mul_of_pos_left
      unfold weight;split <;> decide
    · rw [rank,ite_eq_right h];norm_num [weight];omega

private theorem left_le (J : ℕ→ℕ) (c : ℕ) :
    V J c≤W (WalletUniformScale.mark J) WalletUniformScale.quote c :=
  WalletQuoteUnion.fee_left (fun d _=>(Nat.div_le_self d 8).trans (size d)) c
private theorem right_le (J : ℕ→ℕ) (c : ℕ) :
    V J c≤W (WalletNativeAffordable.cheap J) WalletNativeAffordable.quote c :=
  WalletQuoteUnion.fee_right (fun d _=>(Nat.div_le_self d 128).trans (size d))
    (by intro d _ _;change d/128≤d/8;omega) c

def Residual (J : ℕ→ℕ) (x : ℕ) := 0<x ∧ x%9=1 ∧ Bottom x ∧
    WalletUniformScale.accepts J x=false ∧ WalletUniformScale.ticket x=false ∧
    (∀ h,WalletNativeAffordable.accepts J h=true→x≠WalletNativeAffordable.b h) ∧
    (∀ t,x≠WalletLiteralReciprocal.b t)

theorem criterion (J : ℕ→ℕ) {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ x,0<x → x%9=1 → Q P x) ↔
    ∀ x,Residual J x → TriplingAgreementBelowWith (V J) P x → Q P x :=by
  constructor
  · intro all x res _;exact all x res.1 res.2.1
  · intro cb
    apply (WalletSelectiveQuote.all_iff (program J) hp).mpr
    intro x pos unit bot below
    have xleft : V J x=W (WalletUniformScale.mark J) WalletUniformScale.quote x :=
      (WalletSelectiveQuote.bottom_price (program J) bot).trans (WalletSelectiveQuote.bottom_price (WalletUniformScale.program J) bot).symm
    have xright : V J x=W (WalletNativeAffordable.cheap J) WalletNativeAffordable.quote x :=
      (WalletSelectiveQuote.bottom_price (program J) bot).trans (WalletSelectiveQuote.bottom_price (WalletNativeAffordable.program J) bot).symm
    have bl:=WalletQuoteUnion.transfer xleft (left_le J) below
    have br:=WalletQuoteUnion.transfer xright (right_le J) below
    cases e : WalletUniformScale.accepts J x
    · cases f : WalletUniformScale.ticket x
      · by_cases h : ∃ u,WalletNativeAffordable.accepts J u=true ∧ x=WalletNativeAffordable.b u
        · obtain ⟨u,ok,rfl⟩:=h;exact WalletNativeAffordable.funded J hp u ok br
        by_cases l : ∃ t,x=WalletLiteralReciprocal.b t
        · obtain ⟨t,rfl⟩:=l;exact WalletNativeAffordable.literal J hp t br
        exact cb x ⟨pos,unit,bot,e,f,fun u ok eq=>h ⟨u,ok,eq⟩,fun t eq=>l ⟨t,eq⟩⟩ below
      · exact WalletUniformScale.from_ticket J hp pos unit f bl
    · exact WalletUniformScale.funded J hp pos unit bot e bl

theorem sparse (J : ℕ→ℕ) (late : WalletDeadlinePairs.Diverges J) : Sparse (Residual J) :=by
  have thin:=WalletUniformScale.exceptional J late 1 9 (by decide) (by decide) (by intro t;omega)
  apply (thin.affine_image 1 9 (by decide)).subset
  intro x res
  have e : x=1+9*(x/9) :=by have:=res.2.1;omega
  exact ⟨x/9,e ▸ res.2.2.2.1,e⟩

theorem collatz_iff (J : ℕ→ℕ) :
    (∀ n,0<n → ReachesOne n) ↔
    ∀ x,Residual J x → TriplingAgreementBelowWith (V J) ReachesOne x → Q ReachesOne x :=by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) :=by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  rw [←criterion J hp]
  constructor
  · intro all x pos _
    exact ⟨fun _=>all _ (by omega),fun _=>all _ pos⟩
  · intro all
    apply TriplingNineStackedThree.collatz_of
    intro b p u _ _ _;exact all b p u

#print axioms criterion
#print axioms sparse
#print axioms collatz_iff
end CollatzConjecture.WalletUnifiedResidual
