import Collatz.Ledger.TriplingLowerPhaseThirtyFour149DepthOneHalf
import Collatz.Ledger.TriplingPositiveTailLowGap

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 700

private theorem depthOneGapLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

theorem triplingGapThreePlusTwo_iff_negativeAdjacent {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {y k z : ℕ} (hz : 0 < z) (hy : y + 1 = 2 ^ k * z) :
    (P y ↔ P (3 * y + 2)) ↔ (P (3 ^ k * z - 1) ↔ P (3 * (3 ^ k * z) - 1)) := by
  have hL := depthOneGapLabel hp (adaptive_odd_shift k z hz)
  rw [← hy, Nat.add_sub_cancel] at hL
  have hR := depthOneGapLabel hp (adaptive_odd_shift k (3 * z) (by positivity))
  have hr : 2 ^ k * (3 * z) - 1 = 3 * y + 2 := by
    rw [← mul_left_comm 3, ← hy]
    omega
  rw [hr, show (3 : ℕ) ^ k * (3 * z) = 3 * (3 ^ k * z) by ring] at hR
  exact iff_congr hL hR

/-- The blocked negative adjacent phase has the same gap-two comparison
after two further shortcuts on each arm. -/
theorem triplingNegativeAdjacent_iff_gapTwo {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {N m : ℕ} (hN : N = 4 * m + 1) :
    (P (N - 1) ↔ P (3 * N - 1)) ↔ (P m ↔ P (9 * m + 2)) := by
  have hl : shortcutStep^[2] (N - 1) = m := by
    rw [show N - 1 = 2 ^ 2 * m by omega, shortcutFork_halvings]
  have hr : shortcutStep^[2] (3 * N - 1) = 9 * m + 2 := by
    rw [show 3 * N - 1 = 2 + 2 ^ 2 * (3 * m) by omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 2 = 2 by decide, show shortcutSlope 2 2 = 3 by decide]
    ring
  exact iff_congr (depthOneGapLabel hp hl) (depthOneGapLabel hp hr)

theorem triplingNegativeAdjacent_of_budgetedQuarter {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b N m c : ℕ} (hN : N = 4 * m + 1)
    (h3 : 3 ∣ N) (hm : m % 8 = 2) (hc : 3 * m + 2 = 8 * c)
    (hprice : W c < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (N - 1) ↔ P (3 * N - 1) := by
  obtain ⟨r, hr⟩ := h3
  have hmod : c % 9 = 1 := by omega
  apply (triplingNegativeAdjacent_iff_gapTwo hp hN).mpr
  exact (triplingGapTwo_iff_evenQuarter hp hm hc).mpr (hbelow c (by omega) hmod hprice)

private theorem depthOneGapHalf_iff_negativeAdjacent {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b c h z : ℕ} (hh : 1 ≤ h) (hz : 0 < z)
    (hshape : 2 * c = 2 ^ h * z) (hmod : c % 9 = 1) (hprice : W c < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    (P (2 * c - 1) ↔ P (2 * c)) ↔ (P (3 ^ h * z - 1) ↔ P (3 * (3 ^ h * z) - 1)) := by
  have hsplit : h - 1 + 1 = h := by omega
  have hc : c = 2 ^ (h - 1) * z := by
    rw [← hsplit, pow_succ, show (2 : ℕ) ^ (h - 1) * 2 * z = 2 * (2 ^ (h - 1) * z) by ring] at hshape
    omega
  have hL : P (2 * c - 1) ↔ P (3 ^ h * z - 1) := by
    rw [hshape]
    exact depthOneGapLabel hp (adaptive_odd_shift h z hz)
  have hhalf : P (2 * c) ↔ P c := depthOneGapLabel hp (shortcutFork_halvings 1 c)
  have hpaid := hbelow c (by rw [hc]; positivity) hmod hprice
  have hR : P (9 * c - 1) ↔ P (3 * (3 ^ h * z) - 1) := by
    rw [hc, show 9 * (2 ^ (h - 1) * z) = 2 ^ (h - 1) * (9 * z) by ring]
    have hpowers : (3 : ℕ) ^ (h - 1) * (9 * z) = 3 * (3 ^ h * z) := by
      have he : (3 : ℕ) ^ h = 3 ^ (h - 1) * 3 :=
        (congrArg (fun n : ℕ => (3 : ℕ) ^ n) hsplit.symm).trans (pow_succ _ _)
      rw [he]
      ring
    rw [← hpowers]
    exact depthOneGapLabel hp (adaptive_odd_shift _ _ (by positivity))
  exact iff_congr hL (hhalf.trans (hpaid.trans hR))

/-- One terminal gap-two theorem serves either the free even fold or a
budgeted half of the odd fold. -/
theorem triplingDepthOneNeighbor_of_quarterAfterFold {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b w j a N m c : ℕ}
    (ha : 0 < a) (hshape : 3 * w = 1 + 2 * (1 + 4 ^ j * a))
    (h3 : 3 ∣ N) (hN : N = 4 * m + 1) (hm : m % 8 = 2) (hc : 3 * m + 2 = 8 * c)
    (hprice : W c < W b) (hbelow : TriplingAgreementBelowWith W P b)
    (hprefix : (∃ y k z : ℕ, 1 + 3 ^ j * a = 2 * y ∧ y + 1 = 2 ^ k * z ∧ 0 < z ∧ N = 3 ^ k * z) ∨
      ∃ c' h z : ℕ, 2 + 3 ^ j * a = 2 * c' ∧ 1 ≤ h ∧ 2 * c' = 2 ^ h * z ∧ 0 < z ∧
        N = 3 ^ h * z ∧ c' % 9 = 1 ∧ W c' < W b) : P (2 * w - 1) ↔ P (2 * w) := by
  have hgap := triplingNegativeAdjacent_of_budgetedQuarter hp hN h3 hm hc hprice hbelow
  apply triplingDepthOneNeighbor_of_foldedAdjacent hp ha hshape
  rcases hprefix with ⟨y, k, z, hy, hshape', hz, heq⟩ | ⟨c', h, z, h2, hh, hshape', hz, heq, hmod, hcost⟩
  · rw [heq] at hgap
    rw [hy, show 2 + 3 ^ j * a = 2 * y + 1 by omega]
    exact triplingAdjacentEven_of_gapThreePlusTwo hp ((triplingGapThreePlusTwo_iff_negativeAdjacent hp hz hshape').mpr hgap)
  · rw [heq] at hgap
    rw [h2, show 1 + 3 ^ j * a = 2 * c' - 1 by omega]
    exact (depthOneGapHalf_iff_negativeAdjacent hp hh hz hshape' hmod hcost hbelow).mpr hgap

private theorem depthOneQuarter_light {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {c : ℕ} (hfour : c % 4 = 2) (hc81 : c % 81 = 37) : W c ≤ c := by
  have hAvoid {m r : ℕ} (hm : 4 ∣ m) (hr : r % 4 ≠ 2) : c % m ≠ r := by
    intro h
    have hs := Nat.mod_mod_of_dvd c hm
    rw [h, hfour] at hs
    exact hr hs
  have hAvoidTri {r : ℕ} (hr : r % 81 ≠ 37) : c % 4782969 ≠ r := by
    intro h
    have hs := Nat.mod_mod_of_dvd c (by decide : 81 ∣ 4782969)
    rw [h, hc81] at hs
    exact hr hs
  have h13 : c % 8192 ≠ 2031 := hAvoid (by decide) (by decide)
  have h16 : c % 16 ≠ 1 := hAvoid (by decide) (by decide)
  have h18 : c % 262144 ≠ 194543 := hAvoid (by decide) (by decide)
  have hn17 : c % 1099511627776 ≠ 1099511627759 := hAvoid (by decide) (by decide)
  have hn8 : c % 1099511627776 ≠ 1099511627768 := hAvoid (by decide) (by decide)
  have hn1 : c % 1099511627776 ≠ 1099511627775 := hAvoid (by decide) (by decide)
  have hn0 : c % 1099511627776 ≠ 0 := hAvoid (by decide) (by decide)
  have ht1 : c % 4782969 ≠ 1 := hAvoidTri (by decide)
  have ht17 : c % 4782969 ≠ 4782952 := hAvoidTri (by decide)
  have hLight : extendedTriplingWeight c = c := by
    simp only [extendedTriplingWeight, h13, h16, ht1, ht17, hn17, hn8, hn1, hn0, ite_false, one_mul]
  exact hW.2.2 c hLight (Or.inl (by omega)) h18

/-- The no-fold instance verifies an entire dyadic class of the blocked
depth-one phase under the existing unit-price rules. -/
theorem triplingDepthOneNeighbor_of_quarterClass {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (h512 : w % 512 = 139) (h9 : w % 9 = 1) (hraw : w < b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w - 1) ↔ P (2 * w) := by
  let k := w / 512
  have hW' : w = 139 + 512 * k := by simpa only [k, h512] using (Nat.mod_add_div w 512).symm
  let c := 10 + 36 * k
  let m := 26 + 96 * k
  let y := 4 * m
  have hq : 3 * m + 2 = 8 * c := by dsimp only [m, c]; omega
  have hc4 : c % 4 = 2 := by dsimp only [c]; omega
  have hc81 : c % 81 = 37 := by dsimp only [c] at *; omega
  have hc_lt : c < b := by dsimp only [c]; omega
  have hprice := (depthOneQuarter_light hW hc4 hc81).trans_lt
    (hc_lt.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))
  obtain ⟨a, ha⟩ : ∃ a : ℕ, 2 * y = 1 + a := ⟨2 * y - 1, by dsimp only [y, m]; omega⟩
  have hap : 0 < a := by dsimp only [y, m] at ha; omega
  refine triplingDepthOneNeighbor_of_quarterAfterFold hp (a := a) (j := 0) (N := y + 1) hap
    (by rw [pow_zero, one_mul, ← ha]; dsimp only [y, m]; omega) (by dsimp only [y, m]; omega) rfl
    (by dsimp only [m]; omega) hq hprice hbelow ?_
  left
  exact ⟨y, 0, y + 1, by simpa only [pow_zero, one_mul] using ha.symm,
    by simp, by positivity, by simp⟩

def TriplingDepthOneQuarterBudget (B c : ℕ) : Prop :=
  (extendedTriplingWeight c = c ∧ (c % 4 ≠ 1 ∨ (3 * c + 1) % 512 = 128) ∧
    c % 262144 ≠ 194543 ∧ c < B) ∨ 1048576 * c < B

private theorem depthOneQuarterPrice {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b B c : ℕ} (hB : B ≤ b) (hc : TriplingDepthOneQuarterBudget B c) : W c < W b := by
  have hb : B ≤ W b := hB.trans ((extendedTriplingWeight_ge b).trans (hW.1 b))
  rcases hc with ⟨hL, h4, h18, hlt⟩ | hlt
  · exact (hW.2.2 c hL h4 h18).trans_lt (hlt.trans_le hb)
  · exact (hW.2.1 c).trans_lt (hlt.trans_le hb)

def TriplingDepthOneQuarterFoldGuard (B w : ℕ) : Prop :=
  Odd w ∧ ∃ j a N m c : ℕ, 0 < a ∧ 3 * w = 1 + 2 * (1 + 4 ^ j * a) ∧ N = 4 * m + 1 ∧
    m % 8 = 2 ∧ 3 * m + 2 = 8 * c ∧ c % 9 = 1 ∧ TriplingDepthOneQuarterBudget B c ∧
    ((∃ y k z : ℕ, 1 + 3 ^ j * a = 2 * y ∧ y + 1 = 2 ^ k * z ∧ Odd z ∧ N = 3 ^ k * z) ∨
      ∃ c' h z : ℕ, 2 + 3 ^ j * a = 2 * c' ∧ 1 ≤ h ∧ 2 * c' = 2 ^ h * z ∧ Odd z ∧
        N = 3 ^ h * z ∧ c' % 9 = 1 ∧ TriplingDepthOneQuarterBudget B c')

private theorem depthOneQuarterFold_of_guard {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b B w : ℕ} (hB : B ≤ b) (hguard : TriplingDepthOneQuarterFoldGuard B w)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * w - 1) ↔ P (2 * w) := by
  obtain ⟨_, j, a, N, m, c, ha, hshape, hN, hm, hc, hc9, hcost, hbranch⟩ := hguard
  have h3 : 3 ∣ N := by omega
  apply triplingDepthOneNeighbor_of_quarterAfterFold hp ha hshape h3 hN hm hc
    (depthOneQuarterPrice hW hB hcost) hbelow
  rcases hbranch with ⟨y, k, z, hy, hshape', hz, heq⟩ | ⟨c', h, z, h2, hh, hshape', hz, heq, hmod, hcost'⟩
  · exact Or.inl ⟨y, k, z, hy, hshape', hz.pos, heq⟩
  · exact Or.inr ⟨c', h, z, h2, hh, hshape', hz.pos, heq, hmod, depthOneQuarterPrice hW hB hcost'⟩

def TriplingLowerPhaseThirtyFour149DepthOneQuarterCovered (b : ℕ) : Prop :=
  ∃ d D δ u t w : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * w ∧
    (w % 512 = 139 ∨ TriplingDepthOneQuarterFoldGuard (2 ^ (180 - δ) * t) w)

theorem triplingAgreement_of_lowerPhaseThirtyFour149DepthOneQuarterCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149DepthOneQuarterCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, w, hδ, hM, hd, rfl, hu, ht, hR, hguard⟩ := hc
  apply triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht _ hbelow
  intro hbudget
  rw [hR]
  rcases hguard with h512 | hfold
  · have hdiv : (9 : ℕ) ∣ 3 ^ (113 - δ) := pow_dvd_pow 3 (by omega : 2 ≤ 113 - δ)
    have hbase : triplingLowerPhaseThirtyFour149Neighbor δ t % 9 = 2 := by
      unfold triplingLowerPhaseThirtyFour149Neighbor
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (hdiv.trans (dvd_mul_right _ _)), add_zero]
    have h9 : w % 9 = 1 := by
      rw [hR] at hbase
      omega
    have hcoef : 1151416451 + 3 ^ (113 - δ) < 2 * 2 ^ (180 - δ) := by
      rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
    have hsize : triplingLowerPhaseThirtyFour149Neighbor δ t < 2 * (2 ^ d * u) := calc
      _ ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
        unfold triplingLowerPhaseThirtyFour149Neighbor
        rw [add_mul]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht.pos) _
      _ < (2 * 2 ^ (180 - δ)) * t := Nat.mul_lt_mul_of_pos_right hcoef ht.pos
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hbudget
    rw [hR] at hsize
    exact triplingDepthOneNeighbor_of_quarterClass hp hW h512 h9 (by omega) hbelow
  · exact depthOneQuarterFold_of_guard hp hW hbudget hfold hbelow

#print axioms triplingDepthOneNeighbor_of_quarterAfterFold
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149DepthOneQuarterCovered

end CollatzConjecture
