import Collatz.Ledger.TriplingLowerPhaseThirtyFour149LightRational
import Collatz.Ledger.TriplingLowerPhaseThirtyFour149SingleHalving

namespace CollatzConjecture

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 700

private theorem protectedLong149Coefficient {h r : ℕ} (hh : 8 ≤ h) (hr : 3 * h + 19 ≤ r) :
    (2 ^ 15 * 3 ^ (r / 2 - 8)) * 3 ^ (h + 1) ≤ (2 : ℕ) ^ (r + h) := by
  let k := r - (3 * h + 19)
  let p := r / 2 - 8
  have hm : 2 * (p + (h + 1)) ≤ 5 * h + 5 + k := by dsimp [p, k]; omega
  have hsquared : ((2 ^ 15 * 3 ^ p) * 3 ^ (h + 1)) ^ 2 ≤ ((2 : ℕ) ^ (r + h)) ^ 2 := calc
    _ = 2 ^ 30 * 3 ^ (2 * (p + (h + 1))) := by
      rw [mul_assoc, ← pow_add, mul_pow, ← pow_mul (2 : ℕ) 15 2,
        ← pow_mul (3 : ℕ) (p + (h + 1)) 2, Nat.mul_comm (p + (h + 1)) 2]
    _ ≤ 2 ^ 30 * 3 ^ (5 * h + 5 + k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hm)
    _ = (3 ^ 5) ^ h * ((2 ^ 30 * 3 ^ 5) * 3 ^ k) := by rw [pow_add, pow_add, pow_mul]; ring
    _ ≤ (2 ^ 8) ^ h * (2 ^ 38 * (2 ^ 2) ^ k) := Nat.mul_le_mul
      (Nat.pow_le_pow_left (by decide) _) (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by
      rw [← pow_mul (2 : ℕ) (r + h) 2, show (r + h) * 2 = 8 * h + 38 + 2 * k by dsimp [k]; omega,
        pow_add (2 : ℕ) (8 * h + 38) (2 * k), pow_add (2 : ℕ) (8 * h) 38,
        pow_mul (2 : ℕ) 8 h, pow_mul (2 : ℕ) 2 k]
      ring
  by_contra! hfail
  exact (not_lt_of_ge hsquared) (Nat.pow_lt_pow_left hfail (by decide))

/-- The same raw allowance funds both the fixed odd-nine entry and the
protected positive window whenever the secondary precision dominates the odd run. -/
theorem triplingLowerPhaseThirtyFour149_protectedSecondaryFunding {h r q w : ℕ}
    (hh : 8 ≤ h) (hr : 3 * h + 19 ≤ r) (hshape : 3 ^ (h + 1) * w = 1 + 2 ^ r * q) :
    2 ^ 33 * q ≤ 2 ^ h * w ∧
      triplingPositiveNineteenWindowPrice (triplingPositiveLightTailEnd (r - 5)) * q ≤ 2 ^ h * w := by
  have hx : 2 ^ r * q ≤ 3 ^ (h + 1) * w := by rw [hshape]; exact Nat.le_add_left _ _
  have fund (p : ℕ) (hp : p * 3 ^ (h + 1) ≤ 2 ^ (r + h)) : p * q ≤ 2 ^ h * w := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2 : ℕ) ^ r)
    calc
      _ = p * (2 ^ r * q) := by ring
      _ ≤ p * (3 ^ (h + 1) * w) := Nat.mul_le_mul_left _ hx
      _ = (p * 3 ^ (h + 1)) * w := by ring
      _ ≤ 2 ^ (r + h) * w := Nat.mul_le_mul_right _ hp
      _ = _ := by rw [pow_add, mul_assoc]
  have hentry : (2 : ℕ) ^ 33 * 3 ^ (h + 1) ≤ 2 ^ (r + h) := calc
    _ ≤ 2 ^ 33 * 4 ^ (h + 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = 2 ^ (2 * h + 35) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
      congr 1
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hindex : triplingPositiveLightTailEnd (r - 5) - 5 = r / 2 - 8 := by
    unfold triplingPositiveLightTailEnd
    omega
  have hcoef : triplingPositiveNineteenWindowPrice (triplingPositiveLightTailEnd (r - 5)) ≤
      2 ^ 15 * 3 ^ (r / 2 - 8) := by
    have hpos : 1 ≤ (3 : ℕ) ^ (r / 2 - 8) := Nat.succ_le_of_lt (by positivity)
    rw [triplingPositiveNineteenWindowPrice, hindex]
    norm_num
    omega
  exact ⟨fund _ hentry, (Nat.mul_le_mul_right _ hcoef).trans (fund _ (protectedLong149Coefficient hh hr))⟩

theorem triplingLowerPhaseThirtyFour149_singleHalvingProtectedOfPrices {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w r q : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hh : 2 ≤ h) (hw : Odd w) (hq : Odd q)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hshape : 3 ^ (h + 1) * w = 1 + 2 ^ r * q) (hr : 21 ≤ r)
    (hbudget : 2 ^ (180 - δ) * t ≤ b) (hnine : 2 ^ 33 * q ≤ b)
    (hwindow : triplingPositiveNineteenWindowPrice (triplingPositiveLightTailEnd (r - 5)) * q ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (triplingLowerPhaseThirtyFour149Neighbor δ t) := by
  have h3 : 3 ∣ 3 ^ (h + 1) * w :=
    (show 3 ^ 1 ∣ 3 ^ (h + 1) from pow_dvd_pow 3 (by omega)).trans (dvd_mul_right _ _)
  have hunit : q % 3 ≠ 0 := by
    intro hzero
    have hm := Nat.mod_eq_zero_of_dvd h3
    rw [hshape, Nat.add_mod, Nat.mul_mod, hzero, mul_zero] at hm
    omega
  obtain ⟨hl, hr'⟩ := triplingLowerPhaseThirtyFour149_singleHalvingLifts hp hW
    hδ ht hh hw hR hshape (by omega : 5 ≤ r) hbudget hbelow
  have hcap : 1048576 * triplingPositiveSmallPhaseBase q 13 < W b := by
    have hsmall : 1048576 * triplingPositiveSmallPhaseBase q 13 < 2 ^ 33 * q := by
      have hqpos := hq.pos
      norm_num [triplingPositiveSmallPhaseBase, Nat.mul_add, Nat.mul_assoc]
      omega
    exact hsmall.trans_le (hnine.trans ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  have hentry := (triplingOddNine_of_unitWithBudget hp hW hq hunit hnine hbelow).symm
  have hbridge := triplingAgreement_of_lightPositiveHalvingTail hp hW (by omega : 16 ≤ r - 5)
    hq hentry hcap hwindow hbelow
  exact hl.trans (hbridge.trans hr'.symm)

def TriplingLowerPhaseThirtyFour149ProtectedSecondaryCovered (b : ℕ) : Prop :=
  ∃ d D δ u t h w r q : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ 8 ≤ h ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w ∧
    Odd w ∧ 3 ^ (h + 1) * w = 1 + 2 ^ r * q ∧ Odd q ∧ 3 * h + 19 ≤ r

theorem triplingAgreement_of_lowerPhaseThirtyFour149ProtectedSecondaryCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149ProtectedSecondaryCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, h, w, r, q, hδ, hM, hd, rfl, hu, ht, hh, hR, hw, hshape, hq, hr⟩ := hc
  refine triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht ?_ hbelow
  intro hbudget
  have hcoef : 1151416451 + 3 ^ (113 - δ) ≤ 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hRle : 2 ^ h * w ≤ 2 ^ d * u := calc
    _ = triplingLowerPhaseThirtyFour149Neighbor δ t := hR.symm
    _ ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
      unfold triplingLowerPhaseThirtyFour149Neighbor
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht.pos) _
    _ ≤ _ := (Nat.mul_le_mul_right _ hcoef).trans hbudget
  obtain ⟨hnine, hwindow⟩ := triplingLowerPhaseThirtyFour149_protectedSecondaryFunding hh hr hshape
  exact triplingLowerPhaseThirtyFour149_singleHalvingProtectedOfPrices hp hW hδ ht.pos
    (by omega) hw hq hR hshape (by omega) hbudget (hnine.trans hRle) (hwindow.trans hRle) hbelow

#print axioms triplingLowerPhaseThirtyFour149_protectedSecondaryFunding
#print axioms triplingLowerPhaseThirtyFour149_singleHalvingProtectedOfPrices
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149ProtectedSecondaryCovered

end CollatzConjecture
