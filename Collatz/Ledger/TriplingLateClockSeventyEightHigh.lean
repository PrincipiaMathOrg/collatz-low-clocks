import Collatz.Ledger.TriplingPositiveReferenceAlignment

namespace CollatzConjecture

open Function

private theorem seventyEightLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {l x y : ℕ} (h : shortcutStep^[l] x = y) : P x ↔ P y := by
  subst y
  induction l with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The upper clock-78 endpoint is the companion of an admissible
base with the shorter positive reference 28. -/
theorem triplingLateClock78_upperAttachment {P : ℕ → Prop} {W : ℕ → ℕ}
    (hcap : ∀ c, W c ≤ 1048576 * c) {b w : ℕ} (hw : 3 ≤ w)
    (hprice : 2 ^ 26 * w ≤ W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (54 * w + 28) ↔ P (486 * w + 251) := by
  have hres : (54 * w + 28) % 9 = 1 := by omega
  have hcost : W (54 * w + 28) < W b := (hcap _).trans_lt
    ((show 1048576 * (54 * w + 28) < 2 ^ 26 * w by omega).trans_le hprice)
  have h := hbelow (54 * w + 28) (by omega) hres hcost
  rw [show 9 * (54 * w + 28) - 1 = 486 * w + 251 by omega] at h
  exact h

private def seventyEightLowerReference : TriplingPositiveAffineReference :=
  ⟨4, 10, 0, ⟨2, 0, by decide, by decide⟩⟩

private def seventyEightUpperReference : TriplingPositiveAffineReference :=
  ⟨1, 0, 6, ⟨0, 0, by decide, by decide⟩⟩

/-- Two admissible entries remove the long reference 251 and leave a
four-edge positive interval at every binary depth of at least nine. -/
theorem triplingLateClock78_positiveTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hcap : ∀ c, W c ≤ 1048576 * c)
    {b w : ℕ} (hw : 0 < w) (hbits : 512 ∣ w) (hprice : 2 ^ 26 * w ≤ W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w + 4) ↔ P (486 * w + 251) := by
  obtain ⟨u, hu⟩ := hbits
  have huPos : 0 < u := by omega
  let c := 1 + 729 * u
  have hcPrice : 2 ^ 30 * u ≤ W b :=
    (show 2 ^ 30 * u ≤ 2 ^ 26 * w by omega).trans hprice
  have hcost : W c < W b := (hcap _).trans_lt
    ((show 1048576 * c < 2 ^ 30 * u by dsimp [c]; omega).trans_le hcPrice)
  have hc9 : c % 9 = 1 := by dsimp [c]; omega
  have hpaid := hbelow c (by dsimp [c]; omega) hc9 hcost
  have hland : shortcutStep^[10] (54 * w + 28) = 9 * c - 1 := by
    rw [show 54 * w + 28 = 28 + 2 ^ 10 * (27 * u) by rw [hu]; ring, shortcutIterate_add_pow]
    change 8 + 3 ^ 5 * (27 * u) = _
    dsimp [c]
    omega
  have hwindow := triplingPositive_alignReferencesAbove hp hcap seventyEightLowerReference seventyEightUpperReference
    (G := 0) (numerator := 2 ^ 30) (denominator := 1)
    (by unfold TriplingPositiveAffineReference.Ready; decide)
    (by unfold TriplingPositiveAffineReference.Ready; decide) (by decide) (by decide)
    huPos (by simp) (by simpa only [one_mul] using hcPrice) hbelow
  rw [show seventyEightLowerReference.value u = 2 * w + 4 by
    rw [hu]; dsimp [TriplingPositiveAffineReference.value, seventyEightLowerReference]; ring,
    show seventyEightUpperReference.value u = c by
    dsimp [TriplingPositiveAffineReference.value, seventyEightUpperReference, c]; ring] at hwindow
  exact hwindow.trans (hpaid.trans ((seventyEightLabel hp hland).symm.trans
    (triplingLateClock78_upperAttachment hcap (by omega : 3 ≤ w) hprice hbelow)))

#print axioms triplingLateClock78_upperAttachment
#print axioms triplingLateClock78_positiveTail

end CollatzConjecture
