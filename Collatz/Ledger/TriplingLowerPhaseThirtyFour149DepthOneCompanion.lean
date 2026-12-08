import Collatz.Ledger.TriplingLowerPhaseThirtyFour149DepthOneGap

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 700

private theorem depthOneCompanionLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Paying the odd member of the adjacent pair changes the half's target
from a negative neighboring phase to a gap with offset minus five. -/
theorem triplingDepthOneNeighbor_of_paidCompanion {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b w c : ℕ} (hc : 0 < c)
    (hshape : 3 * w = 2 * (2 * c - 1) + 1) (hmod : (2 * c - 1) % 9 = 1)
    (hprice : W (2 * c - 1) < W b) (hcomp : P c ↔ P (9 * c - 5))
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w - 1) ↔ P (2 * w) := by
  apply triplingDepthOneNeighbor_of_adjacent hp hshape
  have hpaid := hbelow (2 * c - 1) (by omega) hmod hprice
  have hX : P (9 * (2 * c - 1) - 1) ↔ P (9 * c - 5) := by
    rw [show 9 * (2 * c - 1) - 1 = 2 ^ 1 * (9 * c - 5) by omega]
    exact depthOneCompanionLabel hp (shortcutFork_halvings 1 _)
  have hY : P (2 * c - 1 + 1) ↔ P c := by
    rw [show 2 * c - 1 + 1 = 2 ^ 1 * c by omega]
    exact depthOneCompanionLabel hp (shortcutFork_halvings 1 _)
  exact hpaid.trans (hX.trans (hcomp.symm.trans hY.symm))

theorem triplingGapMinusFive_of_paidCompanion {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b k : ℕ}
    (hprice : W (1 + 9 * k) < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (10 + 96 * k) ↔ P (9 * (10 + 96 * k) - 5) := by
  have hL : shortcutStep^[5] (10 + 96 * k) = 1 + 9 * k := by
    rw [show 96 * k = 2 ^ 5 * (3 * k) by ring, shortcutIterate_add_pow,
      show shortcutStep^[5] 10 = 1 by decide, show shortcutSlope 5 10 = 3 by decide]
    ring
  have hR : shortcutStep^[5] (9 * (10 + 96 * k) - 5) = 9 * (1 + 9 * k) - 1 := by
    rw [show 9 * (10 + 96 * k) - 5 = 85 + 2 ^ 5 * (27 * k) by omega, shortcutIterate_add_pow,
      show shortcutStep^[5] 85 = 8 by decide, show shortcutSlope 5 85 = 3 by decide]
    omega
  exact (depthOneCompanionLabel hp hL).trans
    ((hbelow (1 + 9 * k) (by omega) (by omega) hprice).trans (depthOneCompanionLabel hp hR).symm)

private theorem depthOneCompanionLight {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (hn : c % 32 = 19 ∨ c % 4 = 2) (ht : c % 81 = 55 ∨ c % 81 = 28) : W c ≤ c := by
  have hAvoid {m r : ℕ} (hm : 32 ∣ m) (hm' : 4 ∣ m) (hr : r % 32 ≠ 19) (hr' : r % 4 ≠ 2) :
      c % m ≠ r := by
    intro h
    rcases hn with h32 | h4
    · have hs := Nat.mod_mod_of_dvd c hm
      rw [h, h32] at hs
      exact hr hs
    · have hs := Nat.mod_mod_of_dvd c hm'
      rw [h, h4] at hs
      exact hr' hs
  have hAvoidTri {r : ℕ} (hr : r % 81 ≠ 55) (hr' : r % 81 ≠ 28) : c % 4782969 ≠ r := by
    intro h
    have hs := Nat.mod_mod_of_dvd c (by decide : 81 ∣ 4782969)
    rw [h] at hs
    rcases ht with h55 | h28
    · rw [h55] at hs
      exact hr hs
    · rw [h28] at hs
      exact hr' hs
  have h13 : c % 8192 ≠ 2031 := hAvoid (by decide) (by decide) (by decide) (by decide)
  have h18 : c % 262144 ≠ 194543 := hAvoid (by decide) (by decide) (by decide) (by decide)
  have hn17 : c % 1099511627776 ≠ 1099511627759 := hAvoid (by decide) (by decide) (by decide) (by decide)
  have hn8 : c % 1099511627776 ≠ 1099511627768 := hAvoid (by decide) (by decide) (by decide) (by decide)
  have hn1 : c % 1099511627776 ≠ 1099511627775 := hAvoid (by decide) (by decide) (by decide) (by decide)
  have hn0 : c % 1099511627776 ≠ 0 := hAvoid (by decide) (by decide) (by decide) (by decide)
  have hfour : c % 4 ≠ 1 := by rcases hn with h | h <;> omega
  have h16 : c % 16 ≠ 1 := by omega
  have ht1 : c % 4782969 ≠ 1 := hAvoidTri (by decide) (by decide)
  have ht17 : c % 4782969 ≠ 4782952 := hAvoidTri (by decide) (by decide)
  have hLight : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h13, h16, ht1, ht17, hn17, hn8, hn1, hn0, ite_false, one_mul]
  exact hW.2.2 c hLight (Or.inl hfour) h18

private theorem depthOneCompanionSecondPrice {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b B c : ℕ} (hB : B ≤ b) (hc : TriplingDepthOneQuarterBudget B c) : W c < W b := by
  have hb : B ≤ W b := hB.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))
  rcases hc with ⟨hL, h4, h18, hlt⟩ | hlt
  · exact (hW.2.2 c hL h4 h18).trans_lt (hlt.trans_le hb)
  · exact (hW.2.1 c).trans_lt (hlt.trans_le hb)

/-- A second protected comparison covers this entire companion replay
whenever its exact price fits the budget. -/
theorem triplingDepthOneNeighbor_of_companionClocks {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b B w k : ℕ} (hw : w = 13 + 128 * k) (h27 : w % 27 = 10) (hraw : 3 * w < 2 * B) (hB : B ≤ b)
    (hsecond : k % 4 = 1 ∨ TriplingDepthOneQuarterBudget B (1 + 9 * k))
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w - 1) ↔ P (2 * w) := by
  let c := 10 + 96 * k
  have hx : 2 * c - 1 = 19 + 192 * k := by dsimp only [c]; omega
  have hshape : 3 * w = 2 * (2 * c - 1) + 1 := by rw [hw, hx]; omega
  have hx9 : (2 * c - 1) % 9 = 1 := by omega
  have hx81 : (2 * c - 1) % 81 = 55 := by omega
  have hx32 : (2 * c - 1) % 32 = 19 := by rw [hx]; omega
  have he81 : (1 + 9 * k) % 81 = 28 := by omega
  have hWb : B ≤ W b := hB.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))
  have hfirst : W (2 * c - 1) < W b :=
    (depthOneCompanionLight hW (Or.inl hx32) (Or.inl hx81)).trans_lt ((show 2 * c - 1 < B by omega).trans_le hWb)
  have hsecond' : W (1 + 9 * k) < W b := by
    rcases hsecond with hfour | hcost
    · have hc4 : (1 + 9 * k) % 4 = 2 := by omega
      exact (depthOneCompanionLight hW (Or.inr hc4) (Or.inr he81)).trans_lt
        ((show 1 + 9 * k < B by omega).trans_le hWb)
    · exact depthOneCompanionSecondPrice hW hB hcost
  exact triplingDepthOneNeighbor_of_paidCompanion hp (by dsimp [c]; positivity) hshape hx9 hfirst
    (triplingGapMinusFive_of_paidCompanion hp hsecond' hbelow) hbelow

def TriplingLowerPhaseThirtyFour149DepthOneCompanionCovered (b : ℕ) : Prop :=
  ∃ d D δ u t k : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * (13 + 128 * k) ∧
    (k % 4 = 1 ∨ TriplingDepthOneQuarterBudget (2 ^ (180 - δ) * t) (1 + 9 * k))

theorem triplingAgreement_of_lowerPhaseThirtyFour149DepthOneCompanionCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149DepthOneCompanionCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, k, hδ, hM, hd, rfl, hu, ht, hR, hcost⟩ := hc
  apply triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht _ hbelow
  intro hbudget
  have hdiv : (27 : ℕ) ∣ 3 ^ (113 - δ) := pow_dvd_pow 3 (by omega : 3 ≤ 113 - δ)
  have hbase : triplingLowerPhaseThirtyFour149Neighbor δ t % 27 = 20 := by
    unfold triplingLowerPhaseThirtyFour149Neighbor
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hdiv.trans (dvd_mul_right _ _)), add_zero]
  rw [hR] at hbase
  have h27 : (13 + 128 * k) % 27 = 10 := by omega
  have hcoef : 3 * (1151416451 + 3 ^ (113 - δ)) < 4 * 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hsize : triplingLowerPhaseThirtyFour149Neighbor δ t ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
    unfold triplingLowerPhaseThirtyFour149Neighbor
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht.pos) _
  have hmax : 3 * triplingLowerPhaseThirtyFour149Neighbor δ t < 4 * (2 ^ (180 - δ) * t) := calc
    _ ≤ 3 * ((1151416451 + 3 ^ (113 - δ)) * t) := Nat.mul_le_mul_left 3 hsize
    _ < (4 * 2 ^ (180 - δ)) * t := by rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hcoef ht.pos
    _ = _ := by rw [mul_assoc]
  rw [hR] at hmax
  rw [hR]
  exact triplingDepthOneNeighbor_of_companionClocks hp hW rfl h27 (by omega) hbudget hcost hbelow

#print axioms triplingDepthOneNeighbor_of_paidCompanion
#print axioms triplingGapMinusFive_of_paidCompanion
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149DepthOneCompanionCovered

end CollatzConjecture
