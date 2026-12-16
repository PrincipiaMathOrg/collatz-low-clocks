import Collatz.Community.Ledger.WalletSelectiveStack
namespace CollatzConjecture.WalletSelectiveQuote
open TriplingNineStackedThree
open WalletFiveEqualRank (Q)
open WalletSelectiveStack (Eligible)
open private bottom_data from Collatz.Community.Ledger.TriplingNineStackedThree

def W (mark : ℕ→Bool) (quote : ℕ→ℕ) (c : ℕ) := if mark c then quote c else rank c
structure Program (mark : ℕ→Bool) (quote : ℕ→ℕ) where
  outside : ∀ c,mark c=true → ¬Bottom c
  pay : ∀ {P : ℕ→Prop},(∀ n,P n ↔ P (shortcutStep n)) → ∀ c,mark c=true →
    (∀ d,0<d → (Bottom d ∧ d<quote c ∨ mark d=true ∧ quote d<quote c) → Q P d) → Q P c

theorem bottom_price {mark : ℕ→Bool} {quote : ℕ→ℕ} (program : Program mark quote)
    {b : ℕ} (hb : Bottom b) : W mark quote b=b :=by
  have un : mark b=false :=by
    cases h : mark b
    · rfl
    · exact (program.outside b h hb).elim
  obtain ⟨fb,_,tb⟩:=bottom_data b hb
  rw [W,un];simpa [rank,fb,tb,weight]

theorem below {mark quote} (program : Program mark quote) {P : ℕ→Prop}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) {b : ℕ} (hb : Bottom b)
    (old : TriplingAgreementBelowWith rank P b) :
    TriplingAgreementBelowWith (W mark quote) P b :=by
  obtain ⟨fb,_,tb⟩:=bottom_data b hb
  have rb : rank b=b :=by simp [rank,fb,tb,weight]
  have paid : ∀ k,∀ c,quote c=k → k<b → mark c=true → Q P c :=by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro c eq kb test
      apply program.pay hp c test
      intro d pd hd
      rcases hd with ⟨bot,dc⟩|⟨hit,dc⟩
      · obtain ⟨fd,ad,td⟩:=bottom_data d bot
        apply old d pd ad
        rw [rb,rank,ite_eq_left fd,td]
        simpa [weight,eq] using dc.trans (eq ▸ kb)
      · rw [eq] at dc
        exact ih (quote d) dc d rfl (dc.trans kb) hit
  intro c pc ac lt
  rw [bottom_price program hb] at lt
  cases test : mark c with
  | false => apply old c pc ac; simpa [W,test,rb] using lt
  | true => exact paid (quote c) c rfl (by simpa [W,test] using lt) test

theorem all_iff {mark quote} (program : Program mark quote) {P : ℕ→Prop}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ b,0<b → b%9=1 → Q P b) ↔
    ∀ b,0<b → b%9=1 → Bottom b → TriplingAgreementBelowWith (W mark quote) P b → Q P b :=by
  constructor
  · intro h b pb ab _ _;exact h b pb ab
  · intro cb b pb ab
    apply TriplingNineStackedThree.agreement_of hp _ pb ab
    intro x px ax _ bx old
    exact cb x px ax bx (below program hp bx old)
#print axioms bottom_price
#print axioms all_iff
end CollatzConjecture.WalletSelectiveQuote
