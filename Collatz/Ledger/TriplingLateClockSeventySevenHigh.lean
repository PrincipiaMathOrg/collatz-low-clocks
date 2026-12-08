import Collatz.Ledger.TriplingPositiveReferenceAlignment

namespace CollatzConjecture

open Function

set_option maxRecDepth 6500

private theorem seventySevenLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {l x y : ℕ} (h : shortcutStep^[l] x = y) : P x ↔ P y := by
  subst y
  induction l with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Eight shortcuts and a dyadic lift of four put the upper arm on the
companion at the shorter reference 37. -/
theorem triplingLateClock77_upperAttachment {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b w : ℕ} (hw : 0 < w) (hbits : 128 ∣ w) (hprice : 2 ^ 28 * w ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (37 + 3 ^ 8 * (w / 32)) ↔ P (1458 * w + 259) := by
  obtain ⟨r, hr⟩ := hbits
  let c := 37 + 3 ^ 8 * (w / 32)
  have hd : w / 32 = 4 * r := by omega
  have hres : c % 9 = 1 := by dsimp [c]; omega
  have hcost : W c < W b := (hcap _).trans_lt
    ((show 1048576 * c < 2 ^ 28 * w by dsimp [c]; rw [hd, hr]; omega).trans_le hprice)
  have hpaid := hbelow c (by dsimp [c]; omega) hres hcost
  have hland : shortcutStep^[8] (1458 * w + 259) = 83 + 3 ^ 10 * r := by
    rw [show 1458 * w + 259 = 259 + 2 ^ 8 * (3 ^ 6 * r) by rw [hr]; ring,
      shortcutIterate_add_pow]
    change 83 + 3 ^ 4 * (3 ^ 6 * r) = _
    ring
  have hQ : 9 * c - 1 = 2 ^ 2 * (83 + 3 ^ 10 * r) := by
    dsimp [c]
    rw [hd]
    omega
  have hhalf := seventySevenLabel hp (shortcutFork_halvings 2 (83 + 3 ^ 10 * r))
  rw [← hQ] at hhalf
  exact hpaid.trans (hhalf.trans (seventySevenLabel hp hland).symm)

private def seventySevenLowerReference : TriplingPositiveAffineReference :=
  ⟨1, 17, 0, ⟨0, 0, by decide, by decide⟩⟩

private def seventySevenUpperReference : TriplingPositiveAffineReference :=
  ⟨1, 0, 12, ⟨0, 0, by decide, by decide⟩⟩

/-- The two paid reference entries give the uniform clock-77 tail from
binary depth seventeen. -/
theorem triplingLateClock77_positiveTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b w : ℕ} (hw : 0 < w) (hbits : 2 ^ 17 ∣ w) (hprice : 2 ^ 28 * w ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w + 2) ↔ P (1458 * w + 259) := by
  have hfirst := triplingLateClock77_upperAttachment hp hcap hw
    ((by decide : (128 : ℕ) ∣ 2 ^ 17).trans hbits) hprice hbelow
  obtain ⟨u, hu⟩ := hbits
  have huPos : 0 < u := by omega
  have hdiv : w / 32 = 2 ^ 12 * u := by omega
  let a := 37 + 3 ^ 8 * (w / 32)
  let c := 1 + 3 ^ 12 * u
  have hcPrice : 2 ^ 40 * u ≤ W b :=
    (show 2 ^ 40 * u ≤ 2 ^ 28 * w by omega).trans hprice
  have hres : c % 9 = 1 := by dsimp [c]; omega
  have hcost : W c < W b := (hcap _).trans_lt
    ((show 1048576 * c < 2 ^ 40 * u by dsimp [c]; omega).trans_le hcPrice)
  have hpaid := hbelow c (by dsimp [c]; omega) hres hcost
  have hland : shortcutStep^[12] a = 9 * c - 1 := by
    rw [show a = 37 + 2 ^ 12 * (3 ^ 8 * u) by dsimp [a]; rw [hdiv]; ring, shortcutIterate_add_pow]
    change 8 + 3 ^ 6 * (3 ^ 8 * u) = _
    dsimp [c]
    omega
  have hleft := seventySevenLabel hp (shortcutFork_halvings 1 (1 + w))
  rw [show 2 ^ 1 * (1 + w) = 2 * w + 2 by ring] at hleft
  have hwindow := triplingPositive_alignReferencesAbove hp hcap seventySevenLowerReference seventySevenUpperReference
    (G := 0) (numerator := 2 ^ 40) (denominator := 1)
    (by unfold TriplingPositiveAffineReference.Ready; decide)
    (by unfold TriplingPositiveAffineReference.Ready; decide) (by decide) (by decide)
    huPos (by simp) (by simpa only [one_mul] using hcPrice) hbelow
  rw [show seventySevenLowerReference.value u = 1 + w by
    rw [hu]; dsimp [TriplingPositiveAffineReference.value, seventySevenLowerReference]; ring,
    show seventySevenUpperReference.value u = c by
    dsimp [TriplingPositiveAffineReference.value, seventySevenUpperReference, c]; ring] at hwindow
  exact hleft.trans (hwindow.trans (hpaid.trans ((seventySevenLabel hp hland).symm.trans hfirst)))

#print axioms triplingLateClock77_upperAttachment
#print axioms triplingLateClock77_positiveTail

end CollatzConjecture
