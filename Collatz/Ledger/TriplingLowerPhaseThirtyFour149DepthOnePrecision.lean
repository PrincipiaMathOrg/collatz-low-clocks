import Collatz.Ledger.TriplingLowerPhaseThirtyFour149DepthOneRankTransfer
import Collatz.Ledger.TriplingTwoOddRationalBridge

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 750000
set_option exponentiation.threshold 700

private theorem depthOnePrecisionLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem depthOnePositiveProxy_bound {k z : ℕ} (hk : 14 ≤ k) (hz : 0 < z) :
    triplingPositiveMixedProxy k z < 16 * (4 ^ k * z) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  let C := 2 ^ 24 * 3 ^ 5
  have hC : 172 + C < 16 * 4 ^ 14 := by decide
  have hscale : triplingPositiveMixedProxy (14 + j) z ≤ (172 + C) * (4 ^ j * z) := by
    rw [triplingPositiveMixedProxy, show 14 + j - 9 = 5 + j by omega, pow_add]
    rw [show 2 ^ 24 * ((3 ^ 5 * 3 ^ j) * z) = C * (3 ^ j * z) by dsimp only [C]; ring, add_mul]
    have hc : 172 ≤ 172 * (4 ^ j * z) := by
      have hpos : 0 < 4 ^ j * z := by positivity
      simpa only [mul_one] using Nat.mul_le_mul_left 172 (Nat.succ_le_of_lt hpos)
    have hs : 3 ^ j * z ≤ 4 ^ j * z := Nat.mul_le_mul_right z (Nat.pow_le_pow_left (by decide) _)
    exact Nat.add_le_add hc (Nat.mul_le_mul_left C hs)
  refine hscale.trans_lt ((Nat.mul_lt_mul_of_pos_right hC (by positivity : 0 < 4 ^ j * z)).trans_eq ?_)
  rw [pow_add]
  ring

/-- A positive pair with ratio three in its shared displacement can use
the protected phase window after sufficiently many ordinary folds. -/
theorem triplingPositiveTriple_of_protectedPrecision {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b N H z : ℕ} (hN : N = 2 ^ H * z) (hz : Odd z) (hH : 28 ≤ H) (hbudget : 16 * N ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (1 + N) ↔ P (1 + 3 * N) := by
  let k := H / 2
  have hk : 14 ≤ k := by dsimp only [k]; omega
  have hpow : (4 : ℕ) ^ k ≤ 2 ^ H := by
    rw [show (4 : ℕ) ^ k = 2 ^ (2 * k) by rw [pow_mul]; rfl]
    exact Nat.pow_le_pow_right (by decide) (by dsimp only [k]; omega)
  have hprice : triplingPositiveMixedProxy k z < b :=
    (depthOnePositiveProxy_bound hk hz.pos).trans_le
      ((Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right z hpow)).trans (by simpa only [← hN] using hbudget))
  have hL := triplingRationalBridgePhase hp (n := H) (E := 0) (i := k - 1) hz
    (by change k + 0 = k - 1 + 1; omega)
  have hR := triplingRationalBridgePhase hp (n := H) (E := 1) (i := k) hz rfl
  have hwin := triplingPositive_protectedPhaseWindow hp hW (i := k - 1) (j := k)
    (e := H % 2) (f := H % 2) (by omega) (by omega) (by omega) (by omega) hz
    (by rwa [max_eq_right (by omega : k - 1 ≤ k)]) hbelow
  rw [show 1 + N = 1 + 2 ^ H * (3 ^ 0 * z) by rw [hN, pow_zero, one_mul],
    show 1 + 3 * N = 1 + 2 ^ H * (3 ^ 1 * z) by rw [hN]; ring]
  exact hL.trans (hwin.trans hR.symm)

/-- The first common positive pair in the whole parent progression. -/
theorem triplingDepthOneParent_iff_positiveTriple {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (a : ℕ) :
    (P (2 * (77 + 128 * a) - 1) ↔ P (2 * (77 + 128 * a))) ↔
      (P (1 + (16 + 27 * a)) ↔ P (1 + 3 * (16 + 27 * a))) := by
  have hl : shortcutStep^[7] (77 + 128 * a) = 1 + (16 + 27 * a) := by
    rw [show (128 : ℕ) = 2 ^ 7 by decide, shortcutIterate_add_pow,
      show shortcutStep^[7] 77 = 17 by decide, show shortcutSlope 7 77 = 27 by decide]
    omega
  have hr : shortcutStep^[7] (9 * (77 + 128 * a) - 1) = 1 + 3 * (16 + 27 * a) := by
    rw [show 9 * (77 + 128 * a) - 1 = 692 + 2 ^ 7 * (9 * a) by omega, shortcutIterate_add_pow,
      show shortcutStep^[7] 692 = 49 by decide, show shortcutSlope 7 692 = 9 by decide]
    omega
  exact (triplingDepthOneNeighbor_iff_oddCofactor hp (by omega)).trans
    (iff_congr (depthOnePrecisionLabel hp hl) (depthOnePrecisionLabel hp hr))

def TriplingLowerPhaseThirtyFour149DepthOnePrecisionCovered (b : ℕ) : Prop :=
  ∃ d D δ u t a H z : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * (77 + 128 * a) ∧
    16 + 27 * a = 2 ^ H * z ∧ 28 ≤ H ∧ Odd z

theorem triplingAgreement_of_lowerPhaseThirtyFour149DepthOnePrecisionCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingLowerPhaseThirtyFour149DepthOnePrecisionCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, a, H, z, hδ, hM, hd, rfl, hu, ht, hR, hN, hH, hz⟩ := h
  apply triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht _ hbelow
  intro hbudget
  have hcoef : 27 * (1151416451 + 3 ^ (113 - δ)) ≤ 16 * 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hsize : triplingLowerPhaseThirtyFour149Neighbor δ t ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
    unfold triplingLowerPhaseThirtyFour149Neighbor
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht.pos) _
  have hwide : 27 * (triplingLowerPhaseThirtyFour149Neighbor δ t) ≤ 16 * (2 ^ d * u) := calc
    _ ≤ (27 * (1151416451 + 3 ^ (113 - δ))) * t := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hsize
    _ ≤ (16 * 2 ^ (180 - δ)) * t := Nat.mul_le_mul_right _ hcoef
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hbudget
  rw [hR] at hwide ⊢
  exact (triplingDepthOneParent_iff_positiveTriple hp a).mpr
    (triplingPositiveTriple_of_protectedPrecision hp hW hN hz hH (by omega) hbelow)

#print axioms triplingPositiveTriple_of_protectedPrecision
#print axioms triplingDepthOneParent_iff_positiveTriple
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149DepthOnePrecisionCovered

end CollatzConjecture
