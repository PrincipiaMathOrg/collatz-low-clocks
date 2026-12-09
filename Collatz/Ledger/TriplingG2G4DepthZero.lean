import Collatz.Ledger.TriplingSelectiveShallowRank

namespace CollatzConjecture

open Function

private theorem depthZeroClockFour_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n a b : ℕ} (h : shortcutStep^[n] a = b) : P a ↔ P b := by
  subst b
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- In the shortest depth-zero prefix, the lower endpoint is y and the upper
endpoint is 54y−1. A comparison at 8y reduces it to one adjacent negative edge. -/
theorem triplingAgreement_of_depthZeroClockFourAdjacent {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b y : ℕ}
    (hb : b % 32 = 21) (hb9 : b % 9 = 1) (hy : 32 * y = 3 * b + 1)
    (hprice : W (8 * y) < W b)
    (hbelow : TriplingAgreementBelowWith W P b)
    (hadj : P (54 * y - 1) ↔ P (108 * y - 1)) : P b ↔ P (9 * b - 1) := by
  let k := b / 32
  have hb' : b = 21 + 2 ^ 5 * k := by
    have h := Nat.mod_add_div b 32
    dsimp [k]
    omega
  have hy' : y = 2 + 3 * k := by omega
  have hl : shortcutStep^[5] b = y := by
    rw [hb', shortcutIterate_add_pow, show shortcutStep^[5] 21 = 2 by decide,
      show shortcutSlope 5 21 = 3 by decide, hy']
  have hr : shortcutStep^[4] (9 * b - 1) = 54 * y - 1 := by
    rw [show 9 * b - 1 = 188 + 2 ^ 4 * (18 * k) by omega, shortcutIterate_add_pow,
      show shortcutStep^[4] 188 = 107 by decide, show shortcutSlope 4 188 = 9 by decide, hy']
    omega
  have hmod : (8 * y) % 9 = 1 := by
    have hy9 := Nat.mod_add_div y 9
    have hbase9 := Nat.mod_add_div b 9
    omega
  have hc : P (8 * y) ↔ P y :=
    depthZeroClockFour_label hp (shortcutFork_halvings 3 y)
  have hnext : shortcutStep (9 * (8 * y) - 1) = 108 * y - 1 := by
    have ho : ¬ Even (9 * (8 * y) - 1) := by rw [Nat.even_iff]; omega
    simp only [shortcutStep, if_neg ho]
    omega
  exact (depthZeroClockFour_label hp hl).trans (hc.symm.trans
    ((hbelow _ (by omega) hmod hprice).trans
      ((depthZeroClockFour_label hp (n := 1) hnext).trans (hadj.symm.trans (depthZeroClockFour_label hp hr).symm))))

/-- Long lower runs of the shortest depth-zero prefix. -/
def TriplingG2G4DepthZeroCovered (b : ℕ) : Prop := b % 32 = 21 ∧ 4096 ∣ 3 * b + 1

/-- Both the numerical-size comparison and the adjacent return fit the retained full price. -/
theorem triplingAgreement_of_g2G4DepthZeroCovered {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {b : ℕ} (hb9 : b % 9 = 1) (h : TriplingG2G4DepthZeroCovered b)
    (hbelow : TriplingAgreementBelowWith triplingSelectiveRaisedWeight P b) :
    P b ↔ P (9 * b - 1) := by
  rcases h with ⟨hb, e, he⟩
  let y := 128 * e
  have hy : 32 * y = 3 * b + 1 := by dsimp [y]; omega
  have hb512 : b % 512 ≠ 57 := by
    intro heq
    have hm := Nat.mod_mod_of_dvd b (by decide : 32 ∣ 512)
    rw [heq, hb] at hm
    contradiction
  have hb4 : b % 4 = 1 := by rw [← Nat.mod_mod_of_dvd b (by decide : 4 ∣ 32), hb]
  have hshift : (3 * b + 1) % 512 = 0 :=
    Nat.mod_eq_zero_of_dvd ((by decide : 512 ∣ 4096).trans ⟨e, he⟩)
  have hrank : triplingSelectiveRaisedWeight b = 1048576 * b := by
    simp [triplingSelectiveRaisedWeight, hb512, triplingMaximalRaisedWeight, hb4, hshift]
  let hw := triplingSelectiveRaisedWeight_compatible
  have hprice : triplingSelectiveRaisedWeight (8 * y) < triplingSelectiveRaisedWeight b :=
    (hw.2.1 _).trans_lt (by rw [hrank]; omega)
  apply triplingAgreement_of_depthZeroClockFourAdjacent hp hb hb9 hy hprice hbelow
  have hx : (54 * y - 1) + 1 = 2304 * (3 * e) := by dsimp [y]; omega
  have hpay : 1492992 * (3 * e) < triplingSelectiveRaisedWeight b := by rw [hrank]; dsimp [y] at hy; omega
  have hr := triplingAgreement_of_chargedMinusOnePair hp hw (by omega : 0 < 3 * e) hx hpay hbelow
  rwa [show 1 + 2 * (54 * y - 1) = 108 * y - 1 by omega] at hr

#print axioms triplingAgreement_of_depthZeroClockFourAdjacent
#print axioms triplingAgreement_of_g2G4DepthZeroCovered

end CollatzConjecture
