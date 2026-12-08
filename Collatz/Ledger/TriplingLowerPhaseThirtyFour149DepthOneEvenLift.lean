import Collatz.Ledger.TriplingLowerPhaseThirtyFour149DepthOne
import Collatz.Ledger.TriplingLowerPhaseThirtyFour149LightRational
import Collatz.Ledger.TriplingOddNineBudget

namespace CollatzConjecture

open Function

private theorem highEvenAdjacentLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem highEvenAdjacentWindow (H : ℕ) (hH : 33 ≤ H) :
    triplingPositiveNineteenWindowPrice (triplingPositiveLightTailEnd H) ≤ 2 ^ H := by
  let k := triplingPositiveLightTailEnd H - 15
  have hindex : triplingPositiveLightTailEnd H - 5 = 10 + k := by
    dsimp only [k, triplingPositiveLightTailEnd]
    omega
  have hexponent : 30 + 2 * k ≤ H := by
    dsimp only [k, triplingPositiveLightTailEnd]
    omega
  have hpos : 1 ≤ (4 : ℕ) ^ k := Nat.succ_le_of_lt (by positivity)
  have hscale : (3 : ℕ) ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by decide) k
  calc
    _ = 20 + (2 ^ 14 * 3 ^ 10) * 3 ^ k := by
      rw [triplingPositiveNineteenWindowPrice, hindex, pow_add, mul_assoc]
    _ ≤ 20 * 4 ^ k + (2 ^ 14 * 3 ^ 10) * 4 ^ k :=
      Nat.add_le_add (by simpa using Nat.mul_le_mul_left 20 hpos)
        (Nat.mul_le_mul_left _ hscale)
    _ = (20 + 2 ^ 14 * 3 ^ 10) * 4 ^ k := by ring
    _ ≤ 2 ^ 30 * 4 ^ k := Nat.mul_le_mul_right _ (by decide)
    _ = 2 ^ (30 + 2 * k) := by
      simp only [pow_add, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
    _ ≤ 2 ^ H := Nat.pow_le_pow_right (by decide) hexponent

/-- An adjacent pair with a highly divisible even member uses the odd cofactor
and its protected positive tail. The raw even member is an upper bound for
the required budget even if its own weight is much higher. -/
theorem triplingAgreement_of_highEvenAdjacent {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b H z : ℕ} (hH : 33 ≤ H) (hz : Odd z) (hunit : z % 3 ≠ 0)
    (hbudget : 2 ^ H * z ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 ^ H * z) ↔ P (2 ^ H * z + 1) := by
  have hnine : 2 ^ 33 * z ≤ b :=
    (Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide) hH)).trans hbudget
  have hraw := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hsmall : 1048576 * triplingPositiveSmallPhaseBase z 13 < 2 ^ 33 * z := by
    have hpos := hz.pos
    norm_num [triplingPositiveSmallPhaseBase, Nat.mul_add, Nat.mul_assoc]
    omega
  have hwindow := (Nat.mul_le_mul_right z (highEvenAdjacentWindow H hH)).trans hbudget
  have htail := triplingAgreement_of_lightPositiveHalvingTail hp hW (by omega : 16 ≤ H) hz
    (triplingOddNine_of_unitWithBudget hp hW hz hunit hnine hbelow).symm
    (hsmall.trans_le (hnine.trans hraw)) hwindow hbelow
  simpa only [add_comm 1] using
    (highEvenAdjacentLabel hp (shortcutFork_halvings H z)).trans htail

/-- The same comparison can serve any depth-one checkpoint with enough budget
for the even adjacent label. -/
theorem triplingDepthOneNeighbor_of_highEvenAdjacent {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b w H z : ℕ} (hH : 33 ≤ H) (hz : Odd z) (hshape : 3 * w = 2 * (2 ^ H * z) + 1)
    (hbudget : 2 ^ H * z ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w - 1) ↔ P (2 * w) := by
  have hunit : z % 3 ≠ 0 := by
    intro h
    have he : (2 * (2 ^ H * z) + 1) % 3 = 1 := by
      simp [Nat.add_mod, Nat.mul_mod, h]
    rw [← hshape] at he
    omega
  exact triplingDepthOneNeighbor_of_adjacent hp hshape
    (triplingAgreement_of_highEvenAdjacent hp hW hH hz hunit hbudget hbelow)

def TriplingLowerPhaseThirtyFour149DepthOneEvenLiftCovered (b : ℕ) : Prop :=
  ∃ d D δ u t w H z : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧
    b = 2 ^ d * u ∧ u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧
    triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * w ∧
    33 ≤ H ∧ Odd z ∧ 3 * w = 2 * (2 ^ H * z) + 1

theorem triplingAgreement_of_lowerPhaseThirtyFour149DepthOneEvenLiftCovered
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (hW : TriplingRaisedWeightCompatible W) {b : ℕ}
    (hc : TriplingLowerPhaseThirtyFour149DepthOneEvenLiftCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, w, H, z, hδ, hM, hd, rfl, hu, ht, hR, hH, hz, hshape⟩ := hc
  refine triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht ?_ hbelow
  intro hbudget
  have hcoef : 1151416451 + 3 ^ (113 - δ) ≤ 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hle : triplingLowerPhaseThirtyFour149Neighbor δ t ≤ 2 ^ d * u :=
    calc
      _ ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
        unfold triplingLowerPhaseThirtyFour149Neighbor
        rw [add_mul]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht.pos) _
      _ ≤ _ := (Nat.mul_le_mul_right _ hcoef).trans hbudget
  rw [hR] at hle ⊢
  exact triplingDepthOneNeighbor_of_highEvenAdjacent hp hW hH hz hshape (by omega) hbelow

#print axioms triplingAgreement_of_highEvenAdjacent
#print axioms triplingDepthOneNeighbor_of_highEvenAdjacent
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149DepthOneEvenLiftCovered

end CollatzConjecture
