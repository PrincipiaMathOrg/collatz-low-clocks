import Collatz.Ledger.TriplingPositiveReferenceAlignment

namespace CollatzConjecture

open Function

private theorem seventySixLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {l x y : ℕ} (h : shortcutStep^[l] x = y) : P x ↔ P y := by
  subst y
  induction l with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The first shortcut on the upper clock-76 endpoint reaches the
companion at the admissible base with reference 208. -/
theorem triplingLateClock76_upperAttachment {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b w : ℕ} (hw : 17 ≤ w) (hprice : 2 ^ 28 * w ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (243 * w + 208) ↔ P (1458 * w + 1247) := by
  have hres : (243 * w + 208) % 9 = 1 := by omega
  have hcost : W (243 * w + 208) < W b := (hcap _).trans_lt
    ((show 1048576 * (243 * w + 208) < 2 ^ 28 * w by omega).trans_le hprice)
  have hpaid := hbelow (243 * w + 208) (by omega) hres hcost
  have hland : shortcutStep (1458 * w + 1247) = 9 * (243 * w + 208) - 1 := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]
    omega
  exact hpaid.trans (seventySixLabel hp (l := 1) hland).symm

private def seventySixLowerReference : TriplingPositiveAffineReference :=
  ⟨5, 9, 0, ⟨4, 1, by decide, by decide⟩⟩

private def seventySixUpperReference : TriplingPositiveAffineReference :=
  ⟨1, 0, 5, ⟨0, 0, by decide, by decide⟩⟩

/-- The two paid entries give a uniform clock-76 return from binary
depth eight onward. -/
theorem triplingLateClock76_positiveTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b w : ℕ} (hw : 0 < w) (hbits : 2 ^ 8 ∣ w) (hprice : 2 ^ 28 * w ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w + 5) ↔ P (1458 * w + 1247) := by
  obtain ⟨u, hu⟩ := hbits
  have huPos : 0 < u := by omega
  let c := 1 + 243 * u
  have hcPrice : 2 ^ 29 * u ≤ W b :=
    (show 2 ^ 29 * u ≤ 2 ^ 28 * w by omega).trans hprice
  have hres : c % 9 = 1 := by dsimp [c]; omega
  have hcost : W c < W b := (hcap _).trans_lt
    ((show 1048576 * c < 2 ^ 29 * u by dsimp [c]; omega).trans_le hcPrice)
  have hpaid := hbelow c (by dsimp [c]; omega) hres hcost
  have hland : shortcutStep^[8] (243 * w + 208) = 9 * c - 1 := by
    rw [show 243 * w + 208 = 208 + 2 ^ 8 * (243 * u) by rw [hu]; ring, shortcutIterate_add_pow]
    change 8 + 3 ^ 2 * (243 * u) = _
    dsimp [c]
    omega
  have hwindow := triplingPositive_alignReferencesAbove hp hcap seventySixLowerReference seventySixUpperReference
    (G := 0) (numerator := 2 ^ 29) (denominator := 1)
    (by unfold TriplingPositiveAffineReference.Ready; decide)
    (by unfold TriplingPositiveAffineReference.Ready; decide) (by decide) (by decide)
    huPos (by simp) (by simpa only [one_mul] using hcPrice) hbelow
  rw [show seventySixLowerReference.value u = 2 * w + 5 by
    rw [hu]; dsimp [TriplingPositiveAffineReference.value, seventySixLowerReference]; ring,
    show seventySixUpperReference.value u = c by
    dsimp [TriplingPositiveAffineReference.value, seventySixUpperReference, c]; ring] at hwindow
  exact hwindow.trans (hpaid.trans ((seventySixLabel hp hland).symm.trans
    (triplingLateClock76_upperAttachment hp hcap (by omega : 17 ≤ w) hprice hbelow)))

#print axioms triplingLateClock76_upperAttachment
#print axioms triplingLateClock76_positiveTail

end CollatzConjecture
