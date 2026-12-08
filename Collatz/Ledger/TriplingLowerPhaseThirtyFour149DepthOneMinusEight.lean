import Collatz.Ledger.TriplingLowerPhaseThirtyFour149DepthOne
import Collatz.Ledger.TriplingClockTwentySevenEarlyShallow

namespace CollatzConjecture

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private def width149MinusEightStart : EarlySignedAffine := ⟨280720, 1417176⟩

private def width149MinusEightBudget : EarlySignedAffine := ⟨561440, 2834352⟩

private theorem width149MinusEightChecked :
    triplingFundedAffineCheck width149MinusEightBudget ⟨280721, 1417176⟩ (16, 3)
      width149MinusEightStart
      [⟨⟨12322, 62208⟩, true, false, 3, 8⟩,
       ⟨⟨350506, 1769472⟩, false, false, 8, 16⟩] = true := by decide

/-- The shorter replays hit the shared rational reference before either
positive or negative cycle is completed. Three binary digits suffice. -/
theorem triplingAgreement_of_minusEightAdjacent {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x : ℕ} (hbinary : x % 8 = 0) (hternary : x % 177147 = 103573)
    (hbudget : 2 * x ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (x + 1) := by
  have hb : Nat.ModEq 8 x 280720 := hbinary
  have ht : Nat.ModEq 177147 x 280720 := hternary
  have hr : x % 1417176 = 280720 :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 8 177147)).mp ⟨hb, ht⟩
  let j := x / 1417176
  have hx : x = 280720 + 1417176 * j := by
    rw [← hr]
    exact (Nat.mod_add_div x 1417176).symm
  have hb' : width149MinusEightBudget.value j ≤ b := by
    change 561440 + 2834352 * j ≤ b
    omega
  have h := triplingAgreement_of_fundedAffineCheck hp hW width149MinusEightChecked hb' hbelow
  change (P (280720 + 1417176 * j) ↔ P (280721 + 1417176 * j)) at h
  rwa [← hx, show 280721 + 1417176 * j = x + 1 by omega] at h

private theorem width149FreeAdjacentChecked :
    earlySignedCheck ⟨0, 0⟩ ⟨5, 8⟩ 0 (3, 3) ⟨4, 8⟩ [] = true := by decide

/-- Every adjacent checkpoint with a lower label divisible by four can use
the protected mixer or the three-clock ordinary merge. -/
theorem triplingAgreement_of_fourDivisibleAdjacent {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b x : ℕ} (hbinary : x % 4 = 0) (hternary : x % 177147 = 103573)
    (hbudget : 2 * x ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P x ↔ P (x + 1) := by
  have hm : x % 8 % 4 = 0 := (Nat.mod_mod_of_dvd x (by decide : 4 ∣ 8)).trans hbinary
  have hcases : x % 8 = 0 ∨ x % 8 = 4 := by
    have hlt := Nat.mod_lt x (by decide : 0 < (8 : ℕ))
    clear * - hm hlt
    generalize x % 8 = r at hm hlt ⊢
    omega
  rcases hcases with hs | hs
  · exact triplingAgreement_of_minusEightAdjacent hp hW hs hternary hbudget hbelow
  · let j := x / 8
    have hx : x = 4 + 8 * j := by rw [← hs]; exact (Nat.mod_add_div x 8).symm
    have hzero : (⟨0, 0⟩ : EarlySignedAffine).value j ≤ b := by simp [EarlySignedAffine.value]
    have h := earlySignedCheck_sound hp hW width149FreeAdjacentChecked j hzero hbelow
    have h : P (4 + 8 * j) ↔ P (5 + 8 * j) := h
    have hy : 5 + 8 * j = x + 1 := by rw [hx]; omega
    rwa [← hx, hy] at h

/-- The exact width-149 support fixes the ternary residue of the even label. -/
theorem triplingLowerPhaseThirtyFour149_minusEightResidue {δ t w x : ℕ} (hδ : δ ≤ 1)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * w) (hshape : 3 * w = 2 * x + 1) :
    x % 177147 = 103573 := by
  have hD : (177147 : ℕ) ∣ 3 ^ (113 - δ) * t :=
    (pow_dvd_pow 3 (by omega : 11 ≤ 113 - δ)).trans (dvd_mul_right _ _)
  have hr : (triplingLowerPhaseThirtyFour149Neighbor δ t) % 177147 = 1151416451 % 177147 := by
    unfold triplingLowerPhaseThirtyFour149Neighbor
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hD, add_zero, Nat.mod_mod]
  have hs : 2 + 4 * x = 3 * triplingLowerPhaseThirtyFour149Neighbor δ t := by rw [hR]; omega
  have hm : Nat.ModEq 177147 (2 + 4 * x) (2 + 4 * 103573) := by
    change (2 + 4 * x) % 177147 = _
    rw [hs, Nat.mul_mod, hr]
  have hc := (Nat.ModEq.add_left_cancel' 2 hm).cancel_left_of_coprime (by decide : Nat.Coprime 177147 4)
  change x % 177147 = 103573 % 177147 at hc
  exact hc

def TriplingLowerPhaseThirtyFour149DepthOneMinusEightCovered (b : ℕ) : Prop :=
  ∃ d D δ u t w x : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧
    b = 2 ^ d * u ∧ u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧
    triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * w ∧ 3 * w = 2 * x + 1 ∧ x % 4 = 0

theorem triplingAgreement_of_lowerPhaseThirtyFour149DepthOneWithBudget
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hW : TriplingRaisedWeightCompatible W) {d D δ u t w x : ℕ} (hδ : δ ≤ 1)
    (hM : D + δ = 34) (hd : D = d + 2 ∨ D = d + 3) (hu : u = 3 ^ δ + 2 ^ 149 * t)
    (ht : Odd t) (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * w) (hshape : 3 * w = 2 * x + 1)
    (hpair : 2 * x ≤ 2 ^ d * u → (P x ↔ P (x + 1)))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  refine triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht ?_ hbelow
  intro hbudget
  have hcoef : 3 * (1151416451 + 3 ^ (113 - δ)) ≤ 2 * 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hRle : triplingLowerPhaseThirtyFour149Neighbor δ t ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
    unfold triplingLowerPhaseThirtyFour149Neighbor
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht.pos) _
  have hwide : 3 * triplingLowerPhaseThirtyFour149Neighbor δ t ≤ 2 * (2 ^ d * u) := by
    calc
      _ ≤ (3 * (1151416451 + 3 ^ (113 - δ))) * t := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ hRle
      _ ≤ (2 * 2 ^ (180 - δ)) * t := Nat.mul_le_mul_right t hcoef
      _ ≤ 2 * (2 ^ d * u) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ hbudget
  have hprice : 2 * x ≤ 2 ^ d * u := by rw [hR] at hwide; omega
  rw [hR]
  exact triplingDepthOneNeighbor_of_adjacent hp hshape (hpair hprice)

theorem triplingAgreement_of_lowerPhaseThirtyFour149DepthOneMinusEightCovered
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hW : TriplingRaisedWeightCompatible W) {b : ℕ}
    (hc : TriplingLowerPhaseThirtyFour149DepthOneMinusEightCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, w, x, hδ, hM, hd, rfl, hu, ht, hR, hshape, hbinary⟩ := hc
  apply triplingAgreement_of_lowerPhaseThirtyFour149DepthOneWithBudget hp hW hδ hM hd hu ht hR hshape _ hbelow
  intro hprice
  exact
    (triplingAgreement_of_fourDivisibleAdjacent hp hW hbinary
      (triplingLowerPhaseThirtyFour149_minusEightResidue hδ hR hshape) hprice hbelow)

#print axioms triplingAgreement_of_minusEightAdjacent
#print axioms triplingAgreement_of_fourDivisibleAdjacent
#print axioms triplingLowerPhaseThirtyFour149_minusEightResidue
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149DepthOneWithBudget
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149DepthOneMinusEightCovered

end CollatzConjecture
