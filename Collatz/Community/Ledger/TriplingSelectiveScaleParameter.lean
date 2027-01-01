import Collatz.Community.Ledger.TriplingSelectiveScaledRank

/-! Positive scaling outside235 keeps its exact integer grade. Increasing the
scale retains previous-scale proofs at every non235 original parent. -/
namespace CollatzConjecture.TriplingSelectiveScaleParameter
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingLowClockTree (NCover)

noncomputable def weight (t : ℕ) (bl : List (ℕ × ℕ)) (n : ℕ) : ℕ :=
  if n%576=568 then TriplingSelectiveValuationRank.cost 8 n
  else t*TriplingChargedClassRank.rank bl n
noncomputable def shadow (t : ℕ) (bl : List (ℕ × ℕ)) (n : ℕ) : ℕ := weight t bl n/t

theorem weight_four (bl : List (ℕ × ℕ)) (n : ℕ) :
    weight 4 bl n=TriplingSelectiveScaledRank.weight bl n := rfl

theorem weight_at_discount {t : ℕ} {bl : List (ℕ × ℕ)} {n : ℕ}
    (hit : n%576=568) : weight t bl n=TriplingSelectiveValuationRank.cost 8 n := by
  simp only [weight,ite_eq_left hit]

theorem weight_outside {t : ℕ} {bl : List (ℕ × ℕ)} {n : ℕ}
    (outside : n%576≠568) : weight t bl n=t*TriplingChargedClassRank.rank bl n := by
  simp only [weight,ite_eq_right outside]

theorem weight_le_scaled_selected {t : ℕ} (positive : 0<t)
    (bl : List (ℕ × ℕ)) (n : ℕ) :
    weight t bl n≤t*TriplingSelectiveValuationRank.weight bl n := by
  by_cases hit : n%576=568
  · simp only [weight,TriplingSelectiveValuationRank.weight,ite_eq_left hit]
    have h : 1≤t := by omega
    simpa only [one_mul] using Nat.mul_le_mul_right (TriplingSelectiveValuationRank.cost 8 n) h
  · simp only [weight,TriplingSelectiveValuationRank.weight,ite_eq_right hit]
    exact le_rfl

theorem shadow_prices {t : ℕ} (positive : 0<t) (bl : List (ℕ × ℕ)) :
    Prices bl (shadow t bl) := by
  intro x k allowed
  have bound := (weight_le_scaled_selected positive bl (value x k)).trans
    (Nat.mul_le_mul_left t (TriplingSelectiveValuationRank.prices bl x k allowed))
  have strict : weight t bl (value x k)<(value x k+1)*t := by nlinarith
  have div := (Nat.div_lt_iff_lt_mul positive).mpr strict
  unfold shadow
  omega

theorem below_shadow {t : ℕ} (positive : 0<t)
    {bl : List (ℕ × ℕ)} {P : ℕ → Prop} {B : ℕ}
    (below : TriplingAgreementBelowWith (weight t bl) P B) :
    TriplingAgreementBelowWith (shadow t bl) P B := by
  intro c pc ac fee
  apply below c pc ac
  unfold shadow at fee
  have strict := (Nat.div_lt_iff_lt_mul positive).mp fee
  have eqn := Nat.mod_add_div (weight t bl B) t
  have bound : t*(weight t bl B/t)≤weight t bl B := by omega
  exact strict.trans_le (by simpa only [Nat.mul_comm] using bound)

theorem shadow_outside {t : ℕ} (positive : 0<t)
    {bl : List (ℕ × ℕ)} {n : ℕ} (outside : n%576≠568) :
    shadow t bl n=TriplingChargedClassRank.rank bl n := by
  unfold shadow
  rw [weight_outside outside,Nat.mul_div_cancel_left _ positive]

/-- Cross-multiplied prices preserve the unrounded235 grade. -/
theorem cross_bound {s t : ℕ} (increase : s≤t)
    (bl : List (ℕ × ℕ)) (n : ℕ) : s*weight t bl n≤t*weight s bl n := by
  by_cases hit : n%576=568
  · rw [weight_at_discount hit,weight_at_discount hit]
    exact Nat.mul_le_mul_right _ increase
  · rw [weight_outside hit,weight_outside hit]
    exact le_of_eq (by ring)

/-- Retention uses the SAME original parent and its original Below assumption. -/
theorem below_retained {s t : ℕ} (positive : 0<s) (increase : s≤t)
    {bl : List (ℕ × ℕ)} {P : ℕ → Prop} {B : ℕ}
    (outside : B%576≠568)
    (below : TriplingAgreementBelowWith (weight t bl) P B) :
    TriplingAgreementBelowWith (weight s bl) P B := by
  intro c pc ac fee
  apply below c pc ac
  have tpos : 0<t := positive.trans_le increase
  have strict : s*weight t bl c<s*weight t bl B := by
    calc
      s*weight t bl c≤t*weight s bl c := cross_bound increase bl c
      _<t*weight s bl B := Nat.mul_lt_mul_of_pos_left fee tpos
      _=s*weight t bl B := by rw [weight_outside outside,weight_outside outside]; ring
  by_contra no
  have reverse : weight t bl B≤weight t bl c := by omega
  have contrary := Nat.mul_le_mul_left s reverse
  omega

theorem interval_outside {t : ℕ} (positive : 0<t)
    {bl : List (ℕ × ℕ)} {tree : NCover} (checked : gSafe bl 38 38 tree 2 1=true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B n : ℕ} (outside : B%576≠568)
    (below : TriplingAgreementBelowWith (weight t bl) P B)
    (pos : 0<n) (fee : 38*n<TriplingChargedClassRank.rank bl B) : P n ↔ P 1 := by
  apply interval_of checked hp (shadow_prices positive bl) (below_shadow positive below) pos
  simpa only [shadow_outside positive outside] using fee

private theorem charged_outside {bl : List (ℕ × ℕ)} {n : ℕ}
    (free235 : permit bl (568,576)=true) (heavy : ¬Free bl n) : n%576≠568 := by
  intro hit
  have h := permit_free free235 (n/576)
  have eqn : value (568,576) (n/576)=n := by
    simpa only [value,hit] using Nat.mod_add_div n 576
  rw [eqn] at h
  exact heavy h

/-- The same literal interval certificate eliminates every charged parent.
The free-parent callback remains at the exact unrounded weight. -/
theorem agreement {t : ℕ} (positive : 0<t)
    {bl : List (ℕ × ℕ)} {tree : NCover} (checked : gSafe bl 38 38 tree 2 1=true)
    (free235 : permit bl (568,576)=true)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (callback : ∀ n, 0<n → n%9=1 → Free bl n →
      TriplingAgreementBelowWith (weight t bl) P n → (P n ↔ P (9*n-1)))
    {n : ℕ} (pos : 0<n) (adm : n%9=1) : P n ↔ P (9*n-1) := by
  refine TriplingLowClockRank.agreement_of_rank_step (V:=weight t bl) ?_ pos adm
  intro c pc ac below
  by_cases free : Free bl c
  · exact callback c pc ac free below
  · have outside := charged_outside free235 free
    have paid : shadow t bl c=152*c := by
      rw [shadow_outside positive outside,rank_charged free]
    exact TriplingLowClockRank.charged hp pc (R:=shadow t bl c) paid.ge
      (fun _ pn fee => interval_of checked hp (shadow_prices positive bl)
        (below_shadow positive below) pn fee)

#print axioms shadow_prices
#print axioms below_retained
#print axioms agreement
end CollatzConjecture.TriplingSelectiveScaleParameter
