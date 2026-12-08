import Collatz.Ledger.TriplingLowSecondaryShortClosure

namespace CollatzConjecture.TriplingIncomingQuarterDescent

/-- The same physical quarter can be the outer parent of the induction. -/
def Contact (h t b c : ℕ) : Prop :=
  1 ≤ h ∧ Odd t ∧ b%9=1 ∧ 81*b+258=2^(h+8)*t ∧ 32*c=3^(h+1)*t+5

private theorem lowLabels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {u v w : ℕ} (odd : Odd v) (low : 27*u=1+4*v) (step : 3*v+1=32*w) :
    (P (2*u) ↔ P (9*(2*u)-1)) ↔ (P (1+2*w) ↔ P w) := by
  exact triplingAgreement_iff_lowClockSecondaryWidthOne hp (d:=1) (δ:=0) (g:=2) (s:=4)
    (by decide) (by decide) (by decide) (by decide) odd low step (by decide +kernel) (by decide +kernel)

theorem sameComparison {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {h t b c : ℕ} (data : Contact h t b c) :
    (P b ↔ P (9*b-1)) ↔ (P c ↔ P (9*c-1)) := by
  obtain ⟨height,odd,adm,raw,physical⟩ := data
  have rt : 81*b+258=256*(2^h*t) := by
    calc 81*b+258 = 2^(h+8)*t := raw
         _ = 256*(2^h*t) := by rw [pow_add]; ring
  let q := 3^h*t
  have cq : 32*c=3*q+5 := by rw [pow_succ] at physical; dsimp [q]; nlinarith only [physical]
  let u := b/2
  let v := (27*u-1)/4
  let w := 2^h*t-1
  have hb : b=2*u := by dsimp [u]; omega
  have low : 27*u=1+4*v := by dsimp [u,v]; omega
  have step : 3*v+1=32*w := by dsimp [v,w,u]; omega
  have oddV : Odd v := by apply Nat.odd_iff.mpr; dsimp [v,u]; omega
  have lp := lowLabels hp oddV low step
  rw [←hb] at lp
  let z := (q-1)/4
  have q4 : q%4=1 := by omega
  have gap := triplingAgreement_iff_lowSecondaryWidthOneGapTwo hp height odd (w:=w) rfl q4
  have hz : z%8=2 := by dsimp [z]; omega
  have hc : 3*z+2=8*c := by dsimp [z]; omega
  have flip := triplingGapTwo_iff_evenQuarter hp hz hc
  exact lp.trans (gap.trans flip)

theorem priceAbove {h t b c N h₀ : ℕ} (data : Contact h t b c) (height : h₀ ≤ h)
    (threshold : 32*N*2^(h₀+8) ≤ 81*3^(h₀+1)) : N*b<c := by
  obtain ⟨_,_,_,raw,physical⟩ := data
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le height
  have rates : 32*N*2^(h₀+k+8)≤81*3^(h₀+k+1) := by
    rw [show h₀+k+8=(h₀+8)+k by omega,show h₀+k+1=(h₀+1)+k by omega,pow_add 2 (h₀+8) k,pow_add 3 (h₀+1) k]
    simpa only [Nat.mul_assoc] using (Nat.mul_le_mul threshold (Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) k))
  have cmp : 32*N*(81*b+258)≤81*(32*c) := by
    calc 32*N*(81*b+258) = (32*N*2^(h₀+k+8))*t := by rw [raw]; ring
         _ ≤ (81*3^(h₀+k+1))*t := Nat.mul_le_mul_right _ rates
         _ ≤ 81*(32*c) := by rw [physical]; ring_nf; omega
  have cpos : 0<c := by omega
  by_cases z : N=0
  · simpa [z] using cpos
  · nlinarith only [cmp,show 0<N by omega]

/-- Every right-quarter contact at height at least 43 is paid in the reverse
direction for every compatible weight, using the original hypothesis at c. -/
theorem originalAgreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {h t b c : ℕ} (data : Contact h t b c) (height : 43≤h)
    (below : TriplingAgreementBelowWith W P c) : P c ↔ P (9*c-1) := by
  have fee := priceAbove (N:=1048576) data height (by decide +kernel)
  have low := (hw.2.1 b).trans_lt (fee.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have adm := data.2.2.1
  exact (sameComparison hp data).mp (below b (by omega) adm low)

/-- At an originally light smaller parent the same descent works from height nine. -/
theorem originalAgreementOfLight {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {h t b c : ℕ} (data : Contact h t b c) (height : 9≤h) (light : W b≤b)
    (below : TriplingAgreementBelowWith W P c) : P c ↔ P (9*c-1) := by
  have fee := priceAbove (N:=1) data height (by decide +kernel)
  rw [one_mul] at fee
  have low := light.trans_lt (fee.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have adm := data.2.2.1
  exact (sameComparison hp data).mp (below b (by omega) adm low)

#print axioms originalAgreement
#print axioms originalAgreementOfLight
end CollatzConjecture.TriplingIncomingQuarterDescent
