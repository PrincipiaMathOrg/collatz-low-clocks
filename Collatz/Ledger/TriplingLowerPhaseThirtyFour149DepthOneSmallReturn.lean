import Collatz.Ledger.TriplingLowerPhaseThirtyFour149DepthOneRankTransfer
import Collatz.Ledger.TriplingLowerPhaseThirtyFour149DepthOneGap

namespace CollatzConjecture

open Function

set_option maxRecDepth 14000
set_option maxHeartbeats 750000
set_option exponentiation.threshold 700

private theorem depthOneSmallLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Both ordinary paths contract to the same smaller tripling comparison. -/
theorem triplingDepthOneNeighbor_iff_smallBase {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k : ℕ) :
    (P (2 * (1613 + 2048 * k) - 1) ↔ P (2 * (1613 + 2048 * k))) ↔
      (P (64 + 81 * k) ↔ P (9 * (64 + 81 * k) - 1)) := by
  have hL : shortcutStep^[11] (1613 + 2048 * k) = 64 + 81 * k := by
    rw [show (2048 : ℕ) = 2 ^ 11 by decide, shortcutIterate_add_pow,
      show shortcutStep^[11] 1613 = 64 by decide, show shortcutSlope 11 1613 = 81 by decide]
  have hR : shortcutStep^[11] (9 * (1613 + 2048 * k) - 1) = 9 * (64 + 81 * k) - 1 := by
    rw [show 9 * (1613 + 2048 * k) - 1 = 14516 + 2 ^ 11 * (9 * k) by omega, shortcutIterate_add_pow,
      show shortcutStep^[11] 14516 = 575 by decide, show shortcutSlope 11 14516 = 81 by decide]
    omega
  exact (triplingDepthOneNeighbor_iff_oddCofactor hp (by omega)).trans
    (iff_congr (depthOneSmallLabel hp hL) (depthOneSmallLabel hp hR))

/-- An admissible fourfold helper replaces a small-base comparison by an
adjacent negative phase, regardless of the rank at the small odd base. -/
theorem triplingSmallBase_iff_liftedHalfPhase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b c d : ℕ} (hd : 0 < d)
    (hc : 3 * c + 1 = 16 * d) (hc9 : c % 9 = 1) (hprice : W (4 * d) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    (P c ↔ P (9 * c - 1)) ↔ (P (27 * d - 1) ↔ P (81 * d - 1)) := by
  have hLc : ¬ Even c := by rw [Nat.even_iff]; omega
  have hLstep : shortcutStep c = 2 ^ 2 * (2 * d) := by rw [shortcutStep, ite_eq_right hLc]; omega
  have hL := (depthOneSmallLabel hp (k := 1) hLstep).trans
    (depthOneSmallLabel hp (shortcutFork_halvings 2 (2 * d)))
  have hpaid := hbelow (4 * d) (by omega) (by omega) hprice
  have hbase : P (2 * d) ↔ P (4 * d) := by
    have hs : shortcutStep^[1] (4 * d) = 2 * d := by
      rw [show 4 * d = 2 ^ 1 * (2 * d) by ring, shortcutFork_halvings]
    exact (depthOneSmallLabel hp hs).symm
  have hQh : P (9 * (4 * d) - 1) ↔ P (81 * d - 1) := by
    rw [show 9 * (4 * d) = 2 ^ 2 * (9 * d) by ring, show 81 * d = 3 ^ 2 * (9 * d) by ring]
    exact depthOneSmallLabel hp (adaptive_odd_shift 2 (9 * d) (by positivity))
  have hRu : P (9 * c - 1) ↔ P (12 * d - 1) := by
    rw [show 9 * c - 1 = 2 ^ 2 * (12 * d - 1) by omega]
    exact depthOneSmallLabel hp (shortcutFork_halvings 2 _)
  have hR : P (9 * c - 1) ↔ P (27 * d - 1) := hRu.trans (by
    rw [show 12 * d - 1 = 2 ^ 2 * (3 * d) - 1 by omega]
    have hs := adaptive_odd_shift 2 (3 * d) (by positivity)
    rw [show (3 : ℕ) ^ 2 * (3 * d) = 27 * d by ring] at hs
    exact depthOneSmallLabel hp hs)
  exact (iff_congr (hL.trans (hbase.trans (hpaid.trans hQh))) hR).trans iff_comm

/-- The two six-clock words preserve the entire gap-two progression. -/
theorem triplingGapTwo_iff_sixClockPhase {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k : ℕ) :
    (P (6 + 64 * k) ↔ P (9 * (6 + 64 * k) + 2)) ↔ (P (1 + 9 * k) ↔ P (27 * (1 + 9 * k) - 1)) := by
  have hL : shortcutStep^[6] (6 + 64 * k) = 1 + 9 * k := by
    rw [show (64 : ℕ) = 2 ^ 6 by decide, shortcutIterate_add_pow,
      show shortcutStep^[6] 6 = 1 by decide, show shortcutSlope 6 6 = 9 by decide]
  have hR : shortcutStep^[6] (9 * (6 + 64 * k) + 2) = 27 * (1 + 9 * k) - 1 := by
    rw [show 9 * (6 + 64 * k) + 2 = 56 + 2 ^ 6 * (9 * k) by omega, shortcutIterate_add_pow,
      show shortcutStep^[6] 56 = 26 by decide, show shortcutSlope 6 56 = 27 by decide]
    omega
  exact iff_congr (depthOneSmallLabel hp hL) (depthOneSmallLabel hp hR)

/-- After the six-clock word, the remaining upper phase may merge after any
actual binary depth of the comparison base. -/
theorem triplingGapTwo_of_budgetedSixClockPhase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b k j z : ℕ} (hz : 0 < z)
    (hshape : 1 + 9 * k = 2 ^ j * z) (hphase : (3 ^ j * z) % 4 = 3)
    (hprice : W (1 + 9 * k) < W b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (6 + 64 * k) ↔ P (9 * (6 + 64 * k) + 2) := by
  apply (triplingGapTwo_iff_sixClockPhase hp k).mpr
  have hpaid := hbelow (1 + 9 * k) (by omega) (by omega) hprice
  have hq : P (9 * (1 + 9 * k) - 1) ↔ P (9 * (3 ^ j * z) - 1) := by
    rw [hshape, show 9 * (2 ^ j * z) = 2 ^ j * (9 * z) by ring,
      show 9 * (3 ^ j * z) = 3 ^ j * (9 * z) by ring]
    exact depthOneSmallLabel hp (adaptive_odd_shift _ _ (by positivity))
  have ht : P (27 * (1 + 9 * k) - 1) ↔ P (3 * (9 * (3 ^ j * z)) - 1) := by
    rw [hshape, show 27 * (2 ^ j * z) = 2 ^ j * (27 * z) by ring,
      show 3 * (9 * (3 ^ j * z)) = 3 ^ j * (27 * z) by ring]
    exact depthOneSmallLabel hp (adaptive_odd_shift _ _ (by positivity))
  exact hpaid.trans (hq.trans ((adaptive_free_phase hp (x := 9 * (3 ^ j * z)) (by omega)).trans ht.symm))

private theorem depthOneSmallEvenUnit {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {n : ℕ} (h2 : n % 2 = 0) (h8 : n % 8 ≠ 0) (h81 : n % 81 = 28 ∨ n % 81 = 46) : W n ≤ n := by
  have hAvoid {m r : ℕ} (hm : 2 ∣ m) (hr : r % 2 = 1) : n % m ≠ r := by
    intro h
    have he := Nat.mod_mod_of_dvd n hm
    rw [h, h2, hr] at he
    contradiction
  have hAvoidEight {r : ℕ} (hr : r % 8 = 0) : n % 1099511627776 ≠ r := by
    intro h
    have he := Nat.mod_mod_of_dvd n (by decide : 8 ∣ 1099511627776)
    rw [h, hr] at he
    exact h8 he.symm
  have hAvoidTri {r : ℕ} (ha : r % 81 ≠ 28) (hb : r % 81 ≠ 46) : n % 4782969 ≠ r := by
    intro h
    have he := Nat.mod_mod_of_dvd n (by decide : 81 ∣ 4782969)
    rw [h] at he
    rcases h81 with h28 | h46
    · rw [h28] at he
      exact ha he
    · rw [h46] at he
      exact hb he
  have h13 : n % 8192 ≠ 2031 := hAvoid (by decide) (by decide)
  have h16 : n % 16 ≠ 1 := hAvoid (by decide) (by decide)
  have h4 : n % 4 ≠ 1 := hAvoid (by decide) (by decide)
  have h18 : n % 262144 ≠ 194543 := hAvoid (by decide) (by decide)
  have hn17 : n % 1099511627776 ≠ 1099511627759 := hAvoid (by decide) (by decide)
  have hn8 : n % 1099511627776 ≠ 1099511627768 := hAvoidEight (by decide)
  have hn1 : n % 1099511627776 ≠ 1099511627775 := hAvoid (by decide) (by decide)
  have hn0 : n % 1099511627776 ≠ 0 := hAvoidEight (by decide)
  have ht1 : n % 4782969 ≠ 1 := hAvoidTri (by decide) (by decide)
  have ht17 : n % 4782969 ≠ 4782952 := hAvoidTri (by decide) (by decide)
  have hlight : extendedTriplingWeight n = n := by
    simp only [extendedTriplingWeight, h13, h16, ht1, ht17, hn17, hn8, hn1, hn0, ite_false, one_mul]
  exact hW.2.2 n hlight (Or.inl h4) h18

private theorem depthOneSmallSecondArithmetic {d m r : ℕ} (hd : 0 < d)
    (hm : 27 * d = 4 * m + 1) (hr : m = 70 + 512 * r) :
    let q := 1 + 8 * r
    m = 6 + 64 * q ∧ (1 + 9 * q) % 8 = 2 ∧ (1 + 9 * q) % 81 = 46 ∧
      1 + 9 * q < 4 * d ∧ 1 + 9 * q = 2 ^ 1 * (5 + 36 * r) := by
  let q := 1 + 8 * r
  have hM : m = 6 + 64 * q := hr.trans (by dsimp only [q]; ring)
  have he8 : (1 + 9 * q) % 8 = 2 := by dsimp only [q]; omega
  have hm9 : m % 9 = 2 := by omega
  have hE : 64 * (1 + 9 * q) = 9 * m + 10 := by rw [hM]; ring
  have hmod : Nat.ModEq 81 (64 * (1 + 9 * q)) (64 * 46) := by
    change (64 * (1 + 9 * q)) % 81 = 28
    rw [hE]
    omega
  have he81 := hmod.cancel_left_of_coprime (by decide : Nat.Coprime 81 64)
  have hbound : 1 + 9 * q < 4 * d := by omega
  have htwo : 1 + 9 * q = 2 ^ 1 * (5 + 36 * r) := by dsimp only [q]; ring
  exact ⟨hM, he8, he81, hbound, htwo⟩

private theorem depthOneSmallFirstPrice {W : ℕ → ℕ} (hW : TriplingRaisedWeightCompatible W)
    {b c d : ℕ} (hd : Odd d) (hc : c % 27 = 10) (hshape : 3 * c + 1 = 16 * d) (hbound : 4 * d < b) :
    W (4 * d) < W b := by
  have hd2 := Nat.odd_iff.mp hd
  have hhelp81 : (4 * d) % 81 = 28 := by omega
  have hprice := depthOneSmallEvenUnit hW (n := 4 * d) (by omega) (by omega) (Or.inl hhelp81)
  exact hprice.trans_lt (hbound.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b)))

private theorem depthOneSmallProtectedTerminal {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b d : ℕ} (hd : 0 < d) (hbound : 4 * d < b)
    (hphase : d % 4 = 1 ∨ ∃ m : ℕ, 27 * d = 4 * m + 1 ∧ m % 512 = 70)
    (hbelow : TriplingAgreementBelowWith W P b) : P (27 * d - 1) ↔ P (81 * d - 1) := by
  have hWb : b ≤ W b := (extendedTriplingWeight_ge b).trans (hW.1 b)
  have hmul : 3 * (27 * d) = 81 * d := by ring
  rcases hphase with h4 | ⟨m, hm, hm512⟩
  · have hfree := adaptive_free_phase hp (x := 27 * d) (by omega)
    rwa [hmul] at hfree
  · obtain ⟨r, hr⟩ : ∃ r, m = 70 + 512 * r := by
      exact ⟨m / 512, by simpa only [hm512] using (Nat.mod_add_div m 512).symm⟩
    obtain ⟨hM, he8, he81, heBound, htwo⟩ := depthOneSmallSecondArithmetic hd hm hr
    have he2 : (1 + 9 * (1 + 8 * r)) % 2 = 0 := by
      rw [← Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8), he8]
    have he8' : (1 + 9 * (1 + 8 * r)) % 8 ≠ 0 := fun he => (by decide : (2 : ℕ) ≠ 0) (he8.symm.trans he)
    have hsecond : W (1 + 9 * (1 + 8 * r)) < W b :=
      (depthOneSmallEvenUnit hW he2 he8' (Or.inr he81)).trans_lt ((heBound.trans hbound).trans_le hWb)
    have hP : ((3 : ℕ) ^ 1 * (5 + 36 * r)) % 4 = 3 := by
      rw [show (3 : ℕ) ^ 1 * (5 + 36 * r) = 3 + 4 * (3 + 27 * r) by ring]
      omega
    have hgap : P m ↔ P (9 * m + 2) := by
      rw [hM]
      exact triplingGapTwo_of_budgetedSixClockPhase hp (b := b) (k := 1 + 8 * r) (j := 1) (z := 5 + 36 * r)
        (by positivity) htwo hP hsecond hbelow
    have hterm := (triplingNegativeAdjacent_iff_gapTwo hp hm).mpr hgap
    rwa [hmul] at hterm

/-- This protected version computes both comparison prices from the raw
bound. A free terminal phase needs just the first price. -/
theorem triplingDepthOneNeighbor_of_smallProtectedReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b k d : ℕ} (hraw : 1613 + 2048 * k < b) (hd : Odd d) (hshape : 3 * (64 + 81 * k) + 1 = 16 * d)
    (hphase : d % 4 = 1 ∨ ∃ m : ℕ, 27 * d = 4 * m + 1 ∧ m % 512 = 70)
    (hbelow : TriplingAgreementBelowWith W P b) : P (2 * (1613 + 2048 * k) - 1) ↔ P (2 * (1613 + 2048 * k)) := by
  have hbound : 4 * d < b := by omega
  have hc9 : (64 + 81 * k) % 9 = 1 := by omega
  have hc27 : (64 + 81 * k) % 27 = 10 := by omega
  have hfirst := depthOneSmallFirstPrice hW hd hc27 hshape hbound
  have hterm := depthOneSmallProtectedTerminal hp hW hd.pos hbound hphase hbelow
  have hpair := (triplingSmallBase_iff_liftedHalfPhase hp hd.pos hshape hc9 hfirst hbelow).mpr hterm
  exact (triplingDepthOneNeighbor_iff_smallBase hp k).mpr hpair

def TriplingLowerPhaseThirtyFour149DepthOneSmallReturnCovered (b : ℕ) : Prop :=
  ∃ d D δ u t k z : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * (1613 + 2048 * k) ∧
    Odd z ∧ 3 * (64 + 81 * k) + 1 = 16 * z ∧
    (z % 4 = 1 ∨ ∃ m : ℕ, 27 * z = 4 * m + 1 ∧ m % 512 = 70)

theorem triplingAgreement_of_lowerPhaseThirtyFour149DepthOneSmallReturnCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hc : TriplingLowerPhaseThirtyFour149DepthOneSmallReturnCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, k, z, hδ, hM, hd, rfl, hu, ht, hR, hz, hshape, hphase⟩ := hc
  apply triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht _ hbelow
  intro hbudget
  have hcoef : 1151416451 + 3 ^ (113 - δ) < 2 * 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hsize : triplingLowerPhaseThirtyFour149Neighbor δ t < 2 * (2 ^ d * u) := calc
    _ ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
      unfold triplingLowerPhaseThirtyFour149Neighbor
      rw [add_mul]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht.pos) _
    _ < (2 * 2 ^ (180 - δ)) * t := Nat.mul_lt_mul_of_pos_right hcoef ht.pos
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hbudget
  rw [hR] at hsize ⊢
  exact triplingDepthOneNeighbor_of_smallProtectedReturn hp hW (by omega) hz hshape hphase hbelow

#print axioms triplingDepthOneNeighbor_iff_smallBase
#print axioms triplingSmallBase_iff_liftedHalfPhase
#print axioms triplingGapTwo_of_budgetedSixClockPhase
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149DepthOneSmallReturnCovered

end CollatzConjecture
