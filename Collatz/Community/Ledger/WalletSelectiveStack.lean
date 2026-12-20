import Collatz.Community.Ledger.WalletFiveEqualRank

namespace CollatzConjecture.WalletSelectiveStack
open TriplingNineStackedThree
open WalletFiveEqualRank (Q)
open private bottom_data target1 target2 from Collatz.Community.Ledger.TriplingNineStackedThree

/-- Rows 235 and 325 can be admitted individually after verifying their smaller demand. -/
abbrev Eligible (c : ℕ) := c%576=568 ∨ c%576=460
def V (mark : ℕ→Bool) (c : ℕ) := if mark c then c else rank c
abbrev Base (mark : ℕ→Bool) (P : ℕ→Prop) (b : ℕ) :=
  ∀ c,0<c → (Bottom c ∨ mark c=true) → c<b → Q P c
structure Program (mark : ℕ→Bool) where
  eligible : ∀ c,mark c=true → Eligible c
  pay : ∀ {P : ℕ→Prop},(∀ n,P n ↔ P (shortcutStep n)) → ∀ c,mark c=true →
    Base mark P c → Q P c

theorem bottom_price (mark : ℕ→Bool) {c : ℕ} (hc : Bottom c) : V mark c=c :=by
  obtain ⟨fc,_,tc⟩:=bottom_data c hc
  simp [V,rank,fc,tc,weight]

theorem below {mark : ℕ→Bool} (program : Program mark) {P : ℕ→Prop}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) {b : ℕ} (hb : Bottom b)
    (old : TriplingAgreementBelowWith rank P b) :
    TriplingAgreementBelowWith (V mark) P b :=by
  obtain ⟨fb,_,tb⟩:=bottom_data b hb
  have rb : rank b=b :=by simp [rank,fb,tb,weight]
  have paid : ∀ c,c<b → mark c=true → Q P c :=by
    intro c
    induction c using Nat.strong_induction_on with
    | ind c ih =>
      intro cb test
      apply program.pay hp c test
      intro d pd row dc
      rcases row with hd|md
      · obtain ⟨fd,ad,td⟩:=bottom_data d hd
        apply old d pd ad
        rw [rb,rank,ite_eq_left fd,td]
        simpa [weight] using dc.trans cb
      · exact ih d dc (dc.trans cb) md
  intro c pc ac lt
  rw [bottom_price mark hb] at lt
  cases test : mark c with
  | false =>
    apply old c pc ac
    simpa [V,test,rb] using lt
  | true =>
    have cb : c<b :=by simpa [V,test] using lt
    exact paid c cb test

theorem all_iff {mark : ℕ→Bool} (program : Program mark) {P : ℕ→Prop}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ b,0<b → b%9=1 → Q P b) ↔
    ∀ b,0<b → b%9=1 → Bottom b → TriplingAgreementBelowWith (V mark) P b → Q P b :=by
  constructor
  · intro h b pb ab _ _;exact h b pb ab
  · intro cb b pb ab
    apply TriplingNineStackedThree.agreement_of hp _ pb ab
    intro x px ax _ bx old
    exact cb x px ax bx (below program hp bx old)

theorem collatz_of {mark : ℕ→Bool} (program : Program mark)
    (cb : ∀ b,0<b → b%9=1 → Bottom b →
      TriplingAgreementBelowWith (V mark) ReachesOne b → Q ReachesOne b) :
    ∀ n,0<n → ReachesOne n :=by
  have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) :=by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply TriplingNineStackedThree.collatz_of
  intro b pb ab _ hb old
  exact cb b pb ab hb (below program hp hb old)

#print axioms all_iff
#print axioms collatz_of
end CollatzConjecture.WalletSelectiveStack
