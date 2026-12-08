import Collatz.Ledger.TriplingLowerPhaseThirtyFour149DepthOne

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 700

private theorem depthOneFoldLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- An actual all-odd run preserves the gap-three comparison and gives a free merger in one terminal phase. -/
theorem triplingGapThreePlusTwo_freeRun {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {y k z : ℕ} (hz : 0 < z) (hy : y + 1 = 2 ^ k * z) (hphase : (3 ^ k * z) % 4 = 3) :
    P y ↔ P (3 * y + 2) := by
  have hL := depthOneFoldLabel hp (adaptive_odd_shift k z hz)
  rw [← hy, Nat.add_sub_cancel] at hL
  have hR := depthOneFoldLabel hp (adaptive_odd_shift k (3 * z) (by positivity))
  have hr₁ : 2 ^ k * (3 * z) - 1 = 3 * y + 2 := by
    rw [← mul_left_comm 3, ← hy]
    omega
  have hr₂ : (3 : ℕ) ^ k * (3 * z) = 3 * (3 ^ k * z) := by ring
  rw [hr₁, hr₂] at hR
  exact hL.trans ((adaptive_free_phase hp hphase).trans hR.symm)

/-- The even-first adjacent pair reduces to the gap-three pair in one shortcut on each arm. -/
theorem triplingAdjacentEven_of_gapThreePlusTwo {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {y : ℕ} (hgap : P y ↔ P (3 * y + 2)) : P (2 * y) ↔ P (2 * y + 1) := by
  have hpar : ¬ Even (2 * y + 1) := by rw [Nat.even_iff]; omega
  have hodd : shortcutStep (2 * y + 1) = 3 * y + 2 := by
    rw [shortcutStep, ite_eq_right hpar]
    omega
  exact (depthOneFoldLabel hp (shortcutFork_halvings 1 y)).trans
    (hgap.trans (depthOneFoldLabel hp (k := 1) hodd).symm)

/-- Free positive folds keep the adjacent pair while replacing each factor four of its common displacement by three. -/
theorem triplingAdjacentPositiveFoldLabels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (j q : ℕ) (hq : 0 < q) :
    (P (1 + 4 ^ j * q) ↔ P (1 + 3 ^ j * q)) ∧ (P (2 + 4 ^ j * q) ↔ P (2 + 3 ^ j * q)) := by
  induction j generalizing q with
  | zero => simp
  | succ j ih =>
      have hpow : (4 : ℕ) ^ (j + 1) * q = 2 ^ 2 * (4 ^ j * q) := by rw [pow_succ]; ring
      have h₁ : shortcutStep^[2] (1 + 4 ^ (j + 1) * q) = 1 + 3 * (4 ^ j * q) := by
        rw [hpow, shortcutIterate_add_pow, show shortcutStep^[2] 1 = 1 by decide,
          show shortcutSlope 2 1 = 3 by decide]
      have h₂ : shortcutStep^[2] (2 + 4 ^ (j + 1) * q) = 2 + 3 * (4 ^ j * q) := by
        rw [hpow, shortcutIterate_add_pow, show shortcutStep^[2] 2 = 2 by decide,
          show shortcutSlope 2 2 = 3 by decide]
      obtain ⟨ha, hb⟩ := ih (3 * q) (by positivity)
      rw [mul_left_comm 3] at h₁ h₂
      rw [show 3 ^ (j + 1) * q = 3 ^ j * (3 * q) by rw [pow_succ, mul_assoc]]
      exact ⟨(depthOneFoldLabel hp h₁).trans ha, (depthOneFoldLabel hp h₂).trans hb⟩

/-- A depth-one neighbor can first use any number of free positive folds, followed by a return on the smaller pair. -/
theorem triplingDepthOneNeighbor_of_foldedAdjacent {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {w j a : ℕ} (ha : 0 < a) (hshape : 3 * w = 1 + 2 * (1 + 4 ^ j * a))
    (hpair : P (1 + 3 ^ j * a) ↔ P (2 + 3 ^ j * a)) : P (2 * w - 1) ↔ P (2 * w) := by
  obtain ⟨hL, hR⟩ := triplingAdjacentPositiveFoldLabels hp j a ha
  apply triplingDepthOneNeighbor_of_adjacent hp (x := 1 + 4 ^ j * a) (by omega)
  rw [show 1 + 4 ^ j * a + 1 = 2 + 4 ^ j * a by ring]
  exact hL.trans (hpair.trans hR.symm)

/-- The direct or folded even adjacent pair can have an exact free terminal run. -/
def TriplingLowerPhaseThirtyFour149DepthOneEvenGapFreeGuard (δ t : ℕ) : Prop :=
  ∃ w y k z : ℕ, triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * w ∧
    (3 * w = 1 + 4 * y ∨ ∃ j a : ℕ, 0 < a ∧ 3 * w = 1 + 2 * (1 + 4 ^ j * a) ∧ 2 * y = 1 + 3 ^ j * a) ∧
    y + 1 = 2 ^ k * z ∧ Odd z ∧ (3 ^ k * z) % 4 = 3

theorem triplingLowerPhaseThirtyFour149_depthOneEvenGapFree {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {δ t : ℕ}
    (hguard : TriplingLowerPhaseThirtyFour149DepthOneEvenGapFreeGuard δ t) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (triplingLowerPhaseThirtyFour149Neighbor δ t) := by
  obtain ⟨w, y, k, z, hR, hshape, hy, hz, hphase⟩ := hguard
  have hgap := triplingAdjacentEven_of_gapThreePlusTwo hp (triplingGapThreePlusTwo_freeRun hp hz.pos hy hphase)
  rw [hR]
  rcases hshape with h | ⟨j, a, ha, hw, hj⟩
  · exact triplingDepthOneNeighbor_of_adjacent hp (x := 2 * y) (by omega) hgap
  · apply triplingDepthOneNeighbor_of_foldedAdjacent hp ha hw
    rw [← hj, show 2 + 3 ^ j * a = 2 * y + 1 by omega]
    exact hgap

def TriplingLowerPhaseThirtyFour149DepthOneEvenGapFreeCovered (b : ℕ) : Prop :=
  ∃ d D δ u t : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ TriplingLowerPhaseThirtyFour149DepthOneEvenGapFreeGuard δ t

theorem triplingAgreement_of_lowerPhaseThirtyFour149DepthOneEvenGapFreeCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149DepthOneEvenGapFreeCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, hδ, hM, hd, rfl, hu, ht, hguard⟩ := hc
  exact triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht
    (fun _ => triplingLowerPhaseThirtyFour149_depthOneEvenGapFree hp hguard) hbelow

#print axioms triplingGapThreePlusTwo_freeRun
#print axioms triplingAdjacentPositiveFoldLabels
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149DepthOneEvenGapFreeCovered

end CollatzConjecture
