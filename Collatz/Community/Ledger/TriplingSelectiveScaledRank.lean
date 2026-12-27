import Collatz.Community.Ledger.TriplingSelectiveValuationRank

/-! Scaling all non-discounted parents preserves the exact integer grade on the
235 cell. A quotient rank is used only to replay the existing interval proof;
the original induction hypothesis and callback keep the unrounded rank. -/
namespace CollatzConjecture.TriplingSelectiveScaledRank
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingLowClockTree (NCover)

noncomputable def weight (bl : List (ℕ × ℕ)) (n : ℕ) : ℕ :=
  if n%576=568 then TriplingSelectiveValuationRank.cost 8 n
  else 4*TriplingChargedClassRank.rank bl n

noncomputable def shadow (bl : List (ℕ × ℕ)) (n : ℕ) : ℕ := weight bl n/4

theorem weight_le_four_selected (bl : List (ℕ × ℕ)) (n : ℕ) :
    weight bl n≤4*TriplingSelectiveValuationRank.weight bl n := by
  unfold weight TriplingSelectiveValuationRank.weight
  split <;> omega

theorem weight_at_discount {bl : List (ℕ × ℕ)} {n : ℕ} (h : n%576=568) :
    weight bl n=TriplingSelectiveValuationRank.weight bl n := by
  simp only [weight,TriplingSelectiveValuationRank.weight,if_pos h]

theorem weight_outside {bl : List (ℕ × ℕ)} {n : ℕ} (h : n%576≠568) :
    weight bl n=4*TriplingSelectiveValuationRank.weight bl n := by
  simp only [weight,TriplingSelectiveValuationRank.weight,if_neg h]

theorem shadow_outside {bl : List (ℕ × ℕ)} {n : ℕ} (h : n%576≠568) :
    shadow bl n=TriplingChargedClassRank.rank bl n := by
  unfold shadow weight
  rw [if_neg h]
  omega

theorem shadow_prices (bl : List (ℕ × ℕ)) : Prices bl (shadow bl) := by
  intro x k allowed
  have h := weight_le_four_selected bl (value x k)
  have p := TriplingSelectiveValuationRank.prices bl x k allowed
  unfold shadow
  omega

/-- Quotienting is only an auxiliary proof view. The supplied Below assumption
is at the unrounded original weight and the exact same parent B. -/
theorem below_shadow {bl : List (ℕ × ℕ)} {P : ℕ → Prop} {B : ℕ}
    (below : TriplingAgreementBelowWith (weight bl) P B) :
    TriplingAgreementBelowWith (shadow bl) P B := by
  intro c pc ac fee
  apply below c pc ac
  unfold shadow at fee
  omega

/-- Every old selected-rank comparison at a non235 parent is retained. -/
theorem below_selected_outside {bl : List (ℕ × ℕ)} {P : ℕ → Prop} {B : ℕ}
    (outside : B%576≠568)
    (below : TriplingAgreementBelowWith (weight bl) P B) :
    TriplingAgreementBelowWith (TriplingSelectiveValuationRank.weight bl) P B := by
  intro c pc ac fee
  apply below c pc ac
  have h := weight_le_four_selected bl c
  rw [weight_outside outside]
  omega

theorem interval_outside {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1=true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B n : ℕ} (outside : B%576≠568)
    (below : TriplingAgreementBelowWith (weight bl) P B)
    (pos : 0<n) (fee : 38*n<TriplingChargedClassRank.rank bl B) : P n ↔ P 1 := by
  apply interval_of ht hp (shadow_prices bl) (below_shadow below) pos
  simpa only [shadow_outside outside] using fee

private theorem charged_outside {bl : List (ℕ × ℕ)} {n : ℕ}
    (free235 : permit bl (568,576)=true) (heavy : ¬Free bl n) : n%576≠568 := by
  intro hit
  have h := permit_free free235 (n/576)
  have eqn : value (568,576) (n/576)=n := by
    simpa only [value,hit] using Nat.mod_add_div n 576
  rw [eqn] at h
  exact heavy h

/-- The SAME literal interval certificate and SAME old-Free callback suffice.
At235 the callback receives the exact unrounded original integer grade. -/
theorem agreement {bl : List (ℕ × ℕ)} {t : NCover}
    (ht : gSafe bl 38 38 t 2 1=true)
    (free235 : permit bl (568,576)=true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (callback : ∀ n, 0<n → n%9=1 → Free bl n →
      TriplingAgreementBelowWith (weight bl) P n → (P n ↔ P (9*n-1)))
    {n : ℕ} (pos : 0<n) (adm : n%9=1) : P n ↔ P (9*n-1) := by
  refine TriplingLowClockRank.agreement_of_rank_step (V:=weight bl) ?_ pos adm
  intro c pc ac below
  by_cases free : Free bl c
  · exact callback c pc ac free below
  · have outside := charged_outside free235 free
    have paid : shadow bl c=152*c := by
      rw [shadow_outside outside,rank_charged free]
    exact TriplingLowClockRank.charged hp pc (R:=shadow bl c) paid.ge
      (fun _ pn fee => interval_of ht hp (shadow_prices bl) (below_shadow below) pn fee)

#print axioms shadow_prices
#print axioms below_selected_outside
#print axioms agreement
end CollatzConjecture.TriplingSelectiveScaledRank
