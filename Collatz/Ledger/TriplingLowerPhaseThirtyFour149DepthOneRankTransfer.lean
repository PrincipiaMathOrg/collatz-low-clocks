import Collatz.Ledger.TriplingLowerPhaseThirtyFour149DepthOne

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 700

private theorem depthOneRankTransferLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- On the odd-first adjacent branch, the smaller cofactor's own tripling
comparison is the original checkpoint obligation. -/
theorem triplingDepthOneNeighbor_iff_oddCofactor {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {w : ℕ} (h4 : w % 4 = 1) : (P (2 * w - 1) ↔ P (2 * w)) ↔ (P w ↔ P (9 * w - 1)) := by
  let k := w / 4
  have hw : w = 1 + 4 * k := by simpa only [k, h4] using (Nat.mod_add_div w 4).symm
  have hL : shortcutStep^[3] (2 * w - 1) = 2 + 9 * k := by
    rw [show 2 * w - 1 = 1 + 2 ^ 3 * k by omega, shortcutIterate_add_pow,
      show shortcutStep^[3] 1 = 2 by decide, show shortcutSlope 3 1 = 9 by decide]
  have hUpper : shortcutStep^[2] (9 * w - 1) = 2 + 9 * k := by
    rw [show 9 * w - 1 = 8 + 2 ^ 2 * (9 * k) by omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 8 = 2 by decide, show shortcutSlope 2 8 = 1 by decide, one_mul]
  have hl := (depthOneRankTransferLabel hp hL).trans (depthOneRankTransferLabel hp hUpper).symm
  have hr : P (2 * w) ↔ P w := depthOneRankTransferLabel hp (shortcutFork_halvings 1 w)
  exact (iff_congr hl hr).trans iff_comm

private theorem depthOneRankTransferResidue {δ t w : ℕ} (hδ : δ ≤ 1)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * w) : w % 81 = 37 := by
  have hdiv : (81 : ℕ) ∣ 3 ^ (113 - δ) := pow_dvd_pow 3 (by omega : 4 ≤ 113 - δ)
  have hbase : triplingLowerPhaseThirtyFour149Neighbor δ t % 81 = 74 := by
    unfold triplingLowerPhaseThirtyFour149Neighbor
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hdiv.trans (dvd_mul_right _ _)), add_zero]
  rw [hR] at hbase
  omega

private theorem depthOneRankTransferLight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {w : ℕ} (h512 : w % 512 = 213) (h81 : w % 81 = 37) : W w ≤ w := by
  have h32 : w % 32 = 21 := by omega
  have hAvoid {m r : ℕ} (hm : 32 ∣ m) (hr : r % 32 ≠ 21) : w % m ≠ r := by
    intro h
    have he := Nat.mod_mod_of_dvd w hm
    rw [h, h32] at he
    exact hr he
  have hAvoidTri {r : ℕ} (hr : r % 81 ≠ 37) : w % 4782969 ≠ r := by
    intro h
    have he := Nat.mod_mod_of_dvd w (by decide : 81 ∣ 4782969)
    rw [h, h81] at he
    exact hr he
  have h13 : w % 8192 ≠ 2031 := hAvoid (by decide) (by decide)
  have h16 : w % 16 ≠ 1 := by omega
  have h18 : w % 262144 ≠ 194543 := hAvoid (by decide) (by decide)
  have hn17 : w % 1099511627776 ≠ 1099511627759 := hAvoid (by decide) (by decide)
  have hn8 : w % 1099511627776 ≠ 1099511627768 := hAvoid (by decide) (by decide)
  have hn1 : w % 1099511627776 ≠ 1099511627775 := hAvoid (by decide) (by decide)
  have hn0 : w % 1099511627776 ≠ 0 := hAvoid (by decide) (by decide)
  have ht1 : w % 4782969 ≠ 1 := hAvoidTri (by decide)
  have ht17 : w % 4782969 ≠ 4782952 := hAvoidTri (by decide)
  have hLight : extendedTriplingWeight w = w := by
    simp only [extendedTriplingWeight, h13, h16, ht1, ht17, hn17, hn8, hn1, hn0, ite_false, one_mul]
  exact hW.2.2 w hLight (Or.inr (by omega)) h18

private theorem depthOneRankTransferRawBound {b δ t w : ℕ} (hδ : δ ≤ 1) (ht : 0 < t)
    (hR : triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * w)
    (hbudget : 2 ^ (180 - δ) * t ≤ b) : w < b := by
  have hcoef : 1151416451 + 3 ^ (113 - δ) < 2 * 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hsize : triplingLowerPhaseThirtyFour149Neighbor δ t < 2 * b := calc
    _ ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
      unfold triplingLowerPhaseThirtyFour149Neighbor
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht) _
    _ < (2 * 2 ^ (180 - δ)) * t := Nat.mul_lt_mul_of_pos_right hcoef ht
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hbudget
  rw [hR] at hsize
  omega

def TriplingLowerPhaseThirtyFour149DepthOneRankCovered (b : ℕ) : Prop :=
  ∃ d D δ u t w : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * w ∧ w % 4 = 1 ∧
    (w % 512 = 213 ∨ extendedTriplingWeight b = 1048576 * b)

theorem triplingAgreement_of_lowerPhaseThirtyFour149DepthOneRankCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149DepthOneRankCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, w, hδ, hM, hd, rfl, hu, ht, hR, h4, hguard⟩ := hc
  apply triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht _ hbelow
  intro hbudget
  have h81 := depthOneRankTransferResidue hδ hR
  have hraw := depthOneRankTransferRawBound hδ ht.pos hR hbudget
  have hprice : W w < W (2 ^ d * u) := by
    rcases hguard with h512 | hsaturated
    · exact (depthOneRankTransferLight hW h512 h81).trans_lt
        (hraw.trans_le ((extendedTriplingWeight_ge _).trans (hW.1 _)))
    · have hC := hW.1 (2 ^ d * u)
      rw [hsaturated] at hC
      exact (hW.2.1 w).trans_lt ((Nat.mul_lt_mul_of_pos_left hraw (by decide : 0 < (1048576 : ℕ))).trans_le hC)
  rw [hR]
  apply (triplingDepthOneNeighbor_iff_oddCofactor hp h4).mpr
  exact hbelow w (by omega) (by omega) hprice

#print axioms triplingDepthOneNeighbor_iff_oddCofactor
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149DepthOneRankCovered

end CollatzConjecture
