import Collatz.Community.Ledger.TriplingThirtyFiveProfiles

namespace CollatzConjecture.TriplingMinusEightReceiver
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open TriplingThirtyFiveProfiles (core)
open private follow walk_label iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute

private def receiverPermit (x : Form) : Bool := decide (x=(568,576))
private theorem receiver_checked :
    follow receiverPermit (1135,1152) (digits "OOOOHODDIIIRHHH") = some (71,72) := by
  decide +kernel

/-- A charged chart returns through one cheaper helper, with no replacement
of the original induction parent. This primitive is independent of a rank. -/
theorem receiver {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (j : ℕ)
    (budget : V (568+576*j) < V B) :
    P (1135+1152*j) ↔ P (71+72*j) := by
  have ret := walk_label hp (afford:=receiverPermit) (k:=j) ?_
    (digits "OOOOHODDIIIRHHH") (1135,1152) (71,72) receiver_checked
  · exact ret
  · intro c positive admitted allowed
    have eq : c=(568,576) := by
      simpa only [receiverPermit, decide_eq_true_eq] using allowed
    subst c
    exact below (568+576*j) (by omega) (by omega) budget

private theorem coordinates (h z : ℕ) (hh : 2≤h) (hz : 0<z) (hz8 : 8∣z) :
    ∃ j, 3^h*z=72*(j+1) := by
  obtain ⟨a, rfl⟩ : ∃ a, h=a+2 := ⟨h-2,by omega⟩
  obtain ⟨t, rfl⟩ := hz8
  have tp : 0<t := by omega
  have pp : 0<3^a*t := Nat.mul_pos (pow_pos (by decide) _) tp
  refine ⟨3^a*t-1, ?_⟩
  have mul : 3^(a+2)*(8*t)=72*(3^a*t) := by
    rw [pow_add]
    norm_num
    ring
  rw [mul]
  omega

/-- One receiver and the ordinary odd-run merger remove an arbitrary power
of three. All heights and cofactors are quantified, and the original Below
is unchanged. Only the actual price of the displayed helper is required. -/
theorem power_return {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (below : TriplingAgreementBelowWith V P B)
    (h z : ℕ) (hh : 2≤h) (hz : 0<z) (hz8 : 8∣z)
    (budget : V (8*(3^h*z)-8) < V B) :
    P (16*(3^h*z)-17) ↔ P (2^h*z-1) := by
  obtain ⟨j, eq⟩ := coordinates h z hh hz hz8
  have helper : 8*(3^h*z)-8=568+576*j := by rw [eq]; omega
  have ret := receiver hp below j (by simpa only [helper] using budget)
  have to3 : P (16*(3^h*z)-17) ↔ P (3^h*z-1) := by
    rw [eq]
    simpa only [show 16*(72*(j+1))-17=1135+1152*j by omega,
      show 72*(j+1)-1=71+72*j by omega] using ret
  have merge : P (2^h*z-1) ↔ P (3^h*z-1) :=
    iter_label hp (adaptive_odd_shift h z hz)
  exact to3.trans merge.symm

private theorem helper_free : permit core (568,576)=true := by decide +kernel

/-- Intrinsic-price specialization at the shared thirteen-profile core.
It is valid without a global interval theorem. -/
theorem power_return_at_helper_price {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (prices : Prices core V)
    {B : ℕ} (below : TriplingAgreementBelowWith V P B)
    (h z : ℕ) (hh : 2≤h) (hz : 0<z) (hz8 : 8∣z)
    (budget : 8*(3^h*z)-8 < V B) :
    P (16*(3^h*z)-17) ↔ P (2^h*z-1) := by
  obtain ⟨j, eq⟩ := coordinates h z hh hz hz8
  have helper : 8*(3^h*z)-8=568+576*j := by rw [eq]; omega
  have cheap := prices (568,576) j helper_free
  change V (568+576*j) ≤ 568+576*j at cheap
  apply power_return hp below h z hh hz hz8
  rw [helper]
  exact cheap.trans_lt (by simpa only [helper] using budget)

#print axioms receiver
#print axioms power_return
#print axioms power_return_at_helper_price
end CollatzConjecture.TriplingMinusEightReceiver
