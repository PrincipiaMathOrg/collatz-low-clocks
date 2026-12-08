import Collatz.Ledger.TriplingLowerPhaseThirtyFour149

namespace CollatzConjecture

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 700

private theorem chargedHalf149Target {b : ℕ} (hcharge : b % 4782969 = 1 ∨ b % 4782969 = 4782952) :
    extendedTriplingWeight b = 1048576 * b := by
  by_cases h8192 : b % 8192 = 2031
  · simp only [extendedTriplingWeight, ite_eq_left h8192]
  by_cases h16 : b % 16 = 1
  · simp only [extendedTriplingWeight, ite_eq_right h8192, ite_eq_left h16]
  rcases hcharge with hp | hn
  · simp only [extendedTriplingWeight, ite_eq_right h8192, ite_eq_right h16, ite_eq_left hp]
  · have hp : b % 4782969 ≠ 1 := by rw [hn]; decide
    simp only [extendedTriplingWeight, ite_eq_right h8192, ite_eq_right h16, ite_eq_right hp, ite_eq_left hn]

/-- Either ternary charge forces the maximum price for any compatible rank. -/
theorem triplingWeight_maximum_of_ternaryCharge {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hcharge : b % 4782969 = 1 ∨ b % 4782969 = 4782952) :
    W b = 1048576 * b := by
  apply le_antisymm (hW.2.1 b)
  rw [← chargedHalf149Target hcharge]
  exact hW.1 b

private theorem chargedHalf149_double {δ t h w : ℕ} (hh : 1 ≤ h)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w) :
    2 * (2 ^ (h - 1) * w) = triplingLowerPhaseThirtyFour149Neighbor δ t := by
  have hpow : (2 : ℕ) ^ h = 2 * 2 ^ (h - 1) := by
    calc
      _ = 2 ^ (h - 1 + 1) := by rw [Nat.sub_add_cancel hh]
      _ = _ := by rw [pow_succ, mul_comm]
  rw [hR, hpow, mul_assoc]

theorem triplingLowerPhaseThirtyFour149Half_admissible {δ t h w : ℕ} (hδ : δ ≤ 1) (hh : 1 ≤ h)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w) :
    (2 ^ (h - 1) * w) % 9 = 1 := by
  have hd : (9 : ℕ) ∣ 3 ^ (113 - δ) * t :=
    (show 3 ^ 2 ∣ 3 ^ (113 - δ) from pow_dvd_pow 3 (by omega)).trans (dvd_mul_right _ _)
  have hmod : triplingLowerPhaseThirtyFour149Neighbor δ t % 9 = 2 := by
    unfold triplingLowerPhaseThirtyFour149Neighbor
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]
  have hhalf := congrArg (fun x : ℕ => x % 9) (chargedHalf149_double hh hR)
  rw [hmod] at hhalf
  omega

/-- The half comparison only needs a strict allowance at the original
target rank, even if the half itself incurs the full charge. -/
theorem triplingLowerPhaseThirtyFour149_halfOfExtendedRank {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t h w : ℕ} (hδ : δ ≤ 1) (hh : 1 ≤ h) (hw : Odd w)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w)
    (hphase : (3 ^ h * w) % 4 = 3)
    (hprice : 1048576 * (2 ^ (h - 1) * w) < extendedTriplingWeight b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (triplingLowerPhaseThirtyFour149Neighbor δ t) := by
  rw [hR]
  exact triplingAgreement_of_pricedNegativeHalf hp hh hw.pos
    (triplingLowerPhaseThirtyFour149Half_admissible hδ hh hR)
    ((hW.2.1 _).trans_lt (hprice.trans_le (hW.1 _))) hphase hbelow

def TriplingLowerPhaseThirtyFour149ChargedHalfCovered (b : ℕ) : Prop :=
  (b % 4782969 = 1 ∨ b % 4782969 = 4782952) ∧
    ∃ d D δ u t h w : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
      u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ 2 ≤ h ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 ^ h * w ∧
      Odd w ∧ (3 ^ h * w) % 4 = 3

theorem triplingAgreement_of_lowerPhaseThirtyFour149ChargedHalfCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149ChargedHalfCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨hcharge, d, D, δ, u, t, h, w, hδ, hM, hd, rfl, hu, ht, hh, hR, hw, hphase⟩ := hc
  refine triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht ?_ hbelow
  intro hbudget
  have hcoef : 1151416451 + 3 ^ (113 - δ) ≤ 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hRle : triplingLowerPhaseThirtyFour149Neighbor δ t ≤ 2 ^ d * u := calc
    _ ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
      unfold triplingLowerPhaseThirtyFour149Neighbor
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht.pos) _
    _ ≤ _ := (Nat.mul_le_mul_right _ hcoef).trans hbudget
  have hdbl := chargedHalf149_double (by omega : 1 ≤ h) hR
  have hcpos : 0 < 2 ^ (h - 1) * w := Nat.mul_pos (by positivity) hw.pos
  have hlt : 2 ^ (h - 1) * w < 2 ^ d * u := by omega
  have hprice : 1048576 * (2 ^ (h - 1) * w) < extendedTriplingWeight (2 ^ d * u) := by
    rw [chargedHalf149Target hcharge]
    exact Nat.mul_lt_mul_of_pos_left hlt (by decide)
  exact triplingLowerPhaseThirtyFour149_halfOfExtendedRank hp hW hδ (by omega) hw hR hphase hprice hbelow

#print axioms triplingWeight_maximum_of_ternaryCharge
#print axioms triplingLowerPhaseThirtyFour149Half_admissible
#print axioms triplingLowerPhaseThirtyFour149_halfOfExtendedRank
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149ChargedHalfCovered

end CollatzConjecture
