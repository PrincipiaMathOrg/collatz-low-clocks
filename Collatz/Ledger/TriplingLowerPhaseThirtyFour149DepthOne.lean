import Collatz.Ledger.TriplingLowerPhaseThirtyFour149
import Collatz.Ledger.TriplingDepthThreeAdjacent

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 700

private theorem depthOne149Label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A depth-one neighbor reduces to two adjacent positive labels. -/
theorem triplingDepthOneNeighbor_of_adjacent {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {w x : ℕ} (hshape : 3 * w = 2 * x + 1) (hpair : P x ↔ P (x + 1)) : P (2 * w - 1) ↔ P (2 * w) := by
  have hw : Odd w := Nat.odd_iff.mpr (by omega)
  have hleft := depthOne149Label hp (adaptive_odd_shift 1 w hw.pos)
  simp only [pow_one] at hleft
  rw [show 3 * w - 1 = 2 * x by omega] at hleft
  have hr : shortcutStep w = x + 1 := by
    rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hw)]
    omega
  have hright : P (2 * w) ↔ P (x + 1) :=
    (depthOne149Label hp (shortcutFork_halvings 1 w)).trans (depthOne149Label hp (k := 1) hr)
  exact hleft.trans ((depthOne149Label hp (shortcutFork_halvings 1 x)).trans (hpair.trans hright.symm))

private theorem depthOne149ScaledPrice {A k t : ℕ} (ht : 0 < t) :
    172 + A * (3 ^ k * t) ≤ (172 + A) * (4 ^ k * t) := by
  have hpos : 0 < (4 : ℕ) ^ k * t := by positivity
  have hmult := Nat.mul_le_mul_right t (Nat.pow_le_pow_left (by decide : (3 : ℕ) ≤ 4) k)
  have h172 : 172 ≤ 172 * (4 ^ k * t) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left 172 hpos
  rw [add_mul]
  exact Nat.add_le_add h172 (Nat.mul_le_mul_left A hmult)

private theorem depthOne149PositivePrice {B H off t b : ℕ} (hs : B ≤ H) (hi : off + 9 ≤ B / 2)
    (ht : 0 < t) (hbudget : 9 * (2 ^ H * t) ≤ 4 * b)
    (hzero : 4 * triplingPositiveMixedProxy (B / 2 - off) 1 < 9 * 2 ^ B)
    (hone : 4 * triplingPositiveMixedProxy ((B + 1) / 2 - off) 1 < 9 * 2 ^ (B + 1)) :
    triplingPositiveMixedProxy (H / 2 - off) t < b := by
  let S := if H % 2 = B % 2 then B else B + 1
  let k := (H - S) / 2
  let j := S / 2 - off
  have hS : B ≤ S := by dsimp [S]; split_ifs <;> omega
  have hH : H = S + 2 * k := by dsimp only [S, k]; split_ifs <;> omega
  have hj : 9 ≤ j := by dsimp [j]; omega
  have hidx : H / 2 - off = j + k := by dsimp [j]; omega
  have hbase : 4 * triplingPositiveMixedProxy j 1 < 9 * 2 ^ S := by
    dsimp only [j, S]
    split_ifs <;> assumption
  have hscaled : triplingPositiveMixedProxy (H / 2 - off) t ≤ triplingPositiveMixedProxy j 1 * (4 ^ k * t) := by
    rw [hidx, triplingPositiveMixedProxy, show j + k - 9 = (j - 9) + k by omega, pow_add]
    rw [show (2 : ℕ) ^ 24 * ((3 ^ (j - 9) * 3 ^ k) * t) = (2 ^ 24 * 3 ^ (j - 9)) * (3 ^ k * t) by ring]
    simpa only [triplingPositiveMixedProxy, mul_one] using
      (depthOne149ScaledPrice (A := 2 ^ 24 * 3 ^ (j - 9)) (k := k) ht)
  apply Nat.lt_of_mul_lt_mul_left
  calc
    4 * triplingPositiveMixedProxy (H / 2 - off) t ≤
        (4 * triplingPositiveMixedProxy j 1) * (4 ^ k * t) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 4 hscaled
    _ < (9 * 2 ^ S) * (4 ^ k * t) := Nat.mul_lt_mul_of_pos_right hbase (by positivity)
    _ = 9 * (2 ^ H * t) := by
      rw [hH, pow_add (2 : ℕ) S, pow_mul]
      ring
    _ ≤ 4 * b := hbudget

/-- Long lifts of either positive neighboring pair close the depth-one comparison. -/
theorem triplingDepthOneNeighbor_of_positiveAnchors {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b w H z : ℕ} (hz : Odd z) (hbudget : 27 * w ≤ 8 * b)
    (hanchor : (33 ≤ H ∧ w = 1 + 2 ^ (H + 1) * z) ∨ (30 ≤ H ∧ w = 3 + 2 ^ (H + 1) * z))
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w - 1) ↔ P (2 * w) := by
  let t := 3 * z
  have ht : Odd t := (by decide : Odd 3).mul hz
  rcases hanchor with ⟨hH, hw⟩ | ⟨hH, hw⟩
  · let a : TriplingPositiveOneAnchor 1 := ⟨0, 0, by decide, by decide⟩
    let a' : TriplingPositiveOneAnchor 2 := ⟨1, 0, by decide, by decide⟩
    have hx : 3 * w = 2 * (1 + 2 ^ H * t) + 1 := by rw [hw, pow_succ]; dsimp [t]; ring
    have hb : 9 * (2 ^ H * t) ≤ 4 * b := by omega
    let i := H / 2 - 1
    let j := (H - 1) / 2 - 1
    have hmax : max i j = i := by dsimp [i, j]; omega
    have hprice : triplingPositiveMixedProxy (max i j) t < b := by
      rw [hmax]
      exact depthOne149PositivePrice (B := 33) (off := 1) hH (by decide) ht.pos hb (by decide) (by decide)
    have hpair := triplingPositive_commonLift hp hW a a' (H := H) (i := i) (j := j)
      (by dsimp [a]; omega) (by dsimp [a']; omega) ht
      (by dsimp [a, i]; omega) (by dsimp [a', j]; omega)
      (by dsimp [i]; omega) (by dsimp [j]; omega) hprice hbelow
    exact triplingDepthOneNeighbor_of_adjacent hp hx (by
      rw [show 1 + 2 ^ H * t + 1 = 2 + 2 ^ H * t by omega]
      exact hpair)
  · let a : TriplingPositiveOneAnchor 4 := ⟨2, 0, by decide, by decide⟩
    let a' : TriplingPositiveOneAnchor 5 := ⟨4, 1, by decide, by decide⟩
    have hx : 3 * w = 2 * (4 + 2 ^ H * t) + 1 := by rw [hw, pow_succ]; dsimp [t]; ring
    have hb : 9 * (2 ^ H * t) ≤ 4 * b := by omega
    let i := H / 2 - 2
    have hprice : triplingPositiveMixedProxy (max i i) t < b := by
      rw [max_self]
      exact depthOne149PositivePrice (B := 30) (off := 2) hH (by decide) ht.pos hb (by decide) (by decide)
    have hpair := triplingPositive_commonLift hp hW a a' (H := H) (i := i) (j := i)
      (by dsimp [a]; omega) (by dsimp [a']; omega) ht
      (by dsimp [a, i]; omega) (by dsimp [a', i]; omega)
      (by dsimp [i]; omega) (by dsimp [i]; omega) hprice hbelow
    exact triplingDepthOneNeighbor_of_adjacent hp hx (by
      rw [show 4 + 2 ^ H * t + 1 = 5 + 2 ^ H * t by omega]
      exact hpair)

/-- The depth-one rays centered at one and three use a positive window. -/
def TriplingLowerPhaseThirtyFour149DepthOnePositiveGuard (δ t : ℕ) : Prop :=
  ∃ w H z : ℕ, triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * w ∧ Odd z ∧
    ((33 ≤ H ∧ w = 1 + 2 ^ (H + 1) * z) ∨ (30 ≤ H ∧ w = 3 + 2 ^ (H + 1) * z))

theorem triplingLowerPhaseThirtyFour149_depthOnePositive {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hbudget : 2 ^ (180 - δ) * t ≤ b)
    (hguard : TriplingLowerPhaseThirtyFour149DepthOnePositiveGuard δ t)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (triplingLowerPhaseThirtyFour149Neighbor δ t - 1) ↔ P (triplingLowerPhaseThirtyFour149Neighbor δ t) := by
  obtain ⟨w, H, z, hR, hz, hanchor⟩ := hguard
  have hcoef : 27 * (1151416451 + 3 ^ (113 - δ)) ≤ 16 * 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hsize : triplingLowerPhaseThirtyFour149Neighbor δ t ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
    unfold triplingLowerPhaseThirtyFour149Neighbor
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht) _
  have hwide : 27 * triplingLowerPhaseThirtyFour149Neighbor δ t ≤ 16 * b := calc
    _ ≤ (27 * (1151416451 + 3 ^ (113 - δ))) * t := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ hsize
    _ ≤ (16 * 2 ^ (180 - δ)) * t := Nat.mul_le_mul_right _ hcoef
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hbudget
  have hb : 27 * w ≤ 8 * b := by rw [hR] at hwide; omega
  rw [hR]
  exact triplingDepthOneNeighbor_of_positiveAnchors hp hW hz hb hanchor hbelow

def TriplingLowerPhaseThirtyFour149DepthOnePositiveCovered (b : ℕ) : Prop :=
  ∃ d D δ u t : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ TriplingLowerPhaseThirtyFour149DepthOnePositiveGuard δ t

theorem triplingAgreement_of_lowerPhaseThirtyFour149DepthOnePositiveCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149DepthOnePositiveCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, hδ, hM, hd, rfl, hu, ht, hguard⟩ := hc
  exact triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht
    (fun hb => triplingLowerPhaseThirtyFour149_depthOnePositive hp hW hδ ht.pos hb hguard hbelow) hbelow

#print axioms triplingDepthOneNeighbor_of_adjacent
#print axioms triplingDepthOneNeighbor_of_positiveAnchors
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149DepthOnePositiveCovered

end CollatzConjecture
