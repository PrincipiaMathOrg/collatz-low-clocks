import Collatz.Ledger.TriplingLowSecondaryShortClosure
namespace CollatzConjecture.TriplingNarrowWidthOne
theorem quarterOffCharge {s v w h t : ℕ} (step : 3*v+1=2^(s+1)*w)
    (hh : 1≤h) (start : w=2^h*t-1) (phase : (3^h*t)%32=9) :
    ((3*(3^h*t)+5)/32)%27 ≠ 10 := by
  let c := (3*(3^h*t)+5)/32
  change c%27 ≠ 10
  intro charged
  have eq32 : 32*c=3*(3^h*t)+5 := by dsimp [c]; omega
  by_cases one : h=1
  · subst h
    norm_num at eq32 start
    have trit : t%3=2 := by omega
    have divw : 3 ∣ w := by omega
    have divout := dvd_mul_of_dvd_right divw (2^(s+1))
    rw [←step] at divout
    omega
  · have fact : 9 ∣ 3^h := Nat.pow_dvd_pow 3 (show 2≤h by omega)
    obtain ⟨m,hm⟩ := fact
    have mul : 3*(3^h*t)=27*(m*t) := by rw [hm]; ring
    rw [mul] at eq32
    omega

/-- The old width-one short-closure dispatcher still works if a dominating rank
changes only on the ternary class 10 modulo 27. -/
theorem shortClosureAtRank {P : ℕ → Prop} {W V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (raised : ∀ n, W n≤V n) (same : ∀ n, n%27≠10 → V n=W n)
    {b : ℕ} (covered : TriplingLowSecondaryWidthOneCovered b)
    (below : TriplingAgreementBelowWith V P b) : P b ↔ P (9*b-1) := by
  obtain ⟨d,δ,g,s,u,v,w,h,t,hd,hδ,hg,hg',rfl,odd,_,phys,step,clock,width,hh,ht,start,exit⟩ := covered
  apply (triplingAgreement_iff_lowClockSecondaryWidthOne hp hd hδ hg hg' odd phys step clock width).mpr
  rcases exit with free | ⟨phase,old⟩
  · exact triplingAgreement_of_lowSecondaryWidthOneOddExit hp hh ht start free
  · apply triplingAgreement_of_lowSecondaryWidthOneQuarter hp hh ht start phase _ below
    rw [same _ (quarterOffCharge step hh start phase)]
    exact (triplingLowSecondaryQuarterFits_price hw old).trans_le (raised _)
#print axioms shortClosureAtRank
end CollatzConjecture.TriplingNarrowWidthOne
