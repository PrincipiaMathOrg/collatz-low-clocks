import Collatz.Ledger.TriplingClockFortyFiveShallow
import Collatz.Ledger.TriplingLowerPhaseThirtyFour149DepthOneTerminal

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private theorem adjacentGapTerminalLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n x y : ℕ} (he : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterate_succ_apply']
      exact ih.trans (hp _)

private theorem adjacentGapWord (a s z r clock k : ℕ) (hs : 2 ^ clock ∣ s)
    (hz : shortcutStep^[clock] a = z) (hr : shortcutSlope clock a * (s / 2 ^ clock) = r) :
    shortcutStep^[clock] (a + s * k) = z + r * k := by
  have he : 2 ^ clock * (s / 2 ^ clock) * k = s * k := by rw [Nat.mul_div_cancel' hs]
  rw [← he, mul_assoc, shortcutIterate_add_pow, hz, ← mul_assoc, hr]

def triplingAdjacentGapTerminalHelper (c : ℕ) : ℕ := 12 * c + 52

/-- The ordinary gap-two normalization through a multiple of eight. -/
theorem triplingAdjacent_iff_gapTwoAtEighth {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (a : ℕ) :
    (P (8 * a) ↔ P (8 * a + 1)) ↔ (P a ↔ P (9 * a + 2)) := by
  have hL : shortcutStep^[3] (8 * a) = a := shortcutFork_halvings 3 a
  have hR : shortcutStep^[3] (8 * a + 1) = 9 * a + 2 := by
    rw [show 8 * a + 1 = 1 + 2 ^ 3 * a by ring, shortcutIterate_add_pow,
      show shortcutStep^[3] 1 = 2 by decide, show shortcutSlope 3 1 = 9 by decide]
    ring
  exact iff_congr (adjacentGapTerminalLabel hp hL) (adjacentGapTerminalLabel hp hR)

/-- An affordable comparison near the signed references minus one and minus
five closes the whole dyadic gap family. -/
theorem triplingAdjacentGapTerminal_of_price {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {b c : ℕ} (hbin : c % 1048576 = 1048568)
    (h9 : triplingAdjacentGapTerminalHelper c % 9 = 1)
    (hprice : W (triplingAdjacentGapTerminalHelper c) < W b)
    (hbelow : TriplingAgreementBelowWith W P b) : P c ↔ P (c + 1) := by
  let k := c / 1048576
  let a := 131071 + 131072 * k
  let f := triplingAdjacentGapTerminalHelper c
  have hc : c = 1048568 + 1048576 * k := by
    simpa only [hbin, k] using (Nat.mod_add_div c 1048576).symm
  have hca : c = 8 * a := by rw [hc]; dsimp only [a]; ring
  have hf : f = 12582868 + 12582912 * k := by
    dsimp only [f, triplingAdjacentGapTerminalHelper]
    rw [hc]
    ring
  have hl : shortcutStep^[2] a = 294911 + 294912 * k :=
    adjacentGapWord 131071 131072 294911 294912 2 k (by decide) (by decide) (by decide)
  have hlf : shortcutStep^[7] f = 294911 + 294912 * k := by
    rw [hf]
    exact adjacentGapWord 12582868 12582912 294911 294912 7 k (by decide) (by decide) (by decide)
  have hr : shortcutStep^[17] (9 * a + 2) = 1594318 + 1594323 * k := by
    rw [show 9 * a + 2 = 1179641 + 1179648 * k by dsimp only [a]; ring]
    exact adjacentGapWord 1179641 1179648 1594318 1594323 17 k (by decide) (by decide) (by decide)
  have hrf : shortcutStep^[22] (9 * f - 1) = 1594318 + 1594323 * k := by
    rw [show 9 * f - 1 = 113245811 + 113246208 * k by rw [hf]; omega]
    exact adjacentGapWord 113245811 113246208 1594318 1594323 22 k (by decide) (by decide) (by decide)
  have hpaid := hbelow f (by rw [hf]; omega) h9 hprice
  rw [hca]
  apply (triplingAdjacent_iff_gapTwoAtEighth hp a).mpr
  exact (adjacentGapTerminalLabel hp hl).trans ((adjacentGapTerminalLabel hp hlf).symm.trans
    (hpaid.trans ((adjacentGapTerminalLabel hp hrf).trans (adjacentGapTerminalLabel hp hr).symm)))

/-- The actual initial and contracted ternary classes pay the helper at
unit price. -/
theorem triplingAdjacentGapTerminal_of_compatible {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b c : ℕ} (hbin : c % 1048576 = 1048568) (htri : c % 81 = 73 ∨ c % 81 = 37)
    (hbudget : 21 * c < b) (hbelow : TriplingAgreementBelowWith W P b) : P c ↔ P (c + 1) := by
  let f := triplingAdjacentGapTerminalHelper c
  have hc8 : c % 8 = 0 := by omega
  have hf16 : f % 16 = 4 := by dsimp only [f, triplingAdjacentGapTerminalHelper]; omega
  have hf81 : f % 81 = 37 ∨ f % 81 = 10 := by
    dsimp only [f, triplingAdjacentGapTerminalHelper]
    rcases htri with hc | hc <;> omega
  have hf9 : f % 9 = 1 := by rcases hf81 with hh | hh <;> omega
  have hw := triplingEvenHelper_weight_of_residues hW (c := f) (by omega) (by omega) (by omega)
    (by rcases hf81 with hh | hh <;> omega) (by rcases hf81 with hh | hh <;> omega)
  have hfB : f < b := by dsimp only [f, triplingAdjacentGapTerminalHelper]; omega
  have hprice : W f < W b := by rw [hw]; exact hfB.trans_le ((extendedTriplingWeight_ge b).trans (hW.1 b))
  exact triplingAdjacentGapTerminal_of_price hp hbin hf9 hprice hbelow

/-- Any legal number of paid contractions can reach the gap terminal. -/
def TriplingLowerPhaseThirtyFour149DepthOneGapTerminalCovered (b : ℕ) : Prop :=
  ∃ d D δ u t k j : ℕ, δ ≤ 1 ∧ D + δ = 34 ∧ (D = d + 2 ∨ D = d + 3) ∧ b = 2 ^ d * u ∧
    u = 3 ^ δ + 2 ^ 149 * t ∧ Odd t ∧ triplingLowerPhaseThirtyFour149Neighbor δ t = 2 * (461 + 512 * k) ∧
    32768 ^ j ∣ triplingAdjacentDisplacement (73 + 81 * k) ∧
    (triplingAdjacentContractedBase^[j] (73 + 81 * k)) % 1048576 = 1048568

theorem triplingAgreement_of_lowerPhaseThirtyFour149DepthOneGapTerminalCovered
    {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingLowerPhaseThirtyFour149DepthOneGapTerminalCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, D, δ, u, t, k, j, hδ, hM, hd, rfl, hu, ht, hR, hdepth, hbin⟩ := h
  apply triplingAgreement_of_lowerPhaseThirtyFour149OfCheckpoint hp hW hδ hM hd hu ht _ hbelow
  intro hbudget
  have hcoef : 27 * (1151416451 + 3 ^ (113 - δ)) ≤ 16 * 2 ^ (180 - δ) := by
    rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide
  have hsize : triplingLowerPhaseThirtyFour149Neighbor δ t ≤ (1151416451 + 3 ^ (113 - δ)) * t := by
    unfold triplingLowerPhaseThirtyFour149Neighbor
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ ht.pos) _
  have hwide : 27 * triplingLowerPhaseThirtyFour149Neighbor δ t ≤ 16 * (2 ^ d * u) := calc
    _ ≤ (27 * (1151416451 + 3 ^ (113 - δ))) * t := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hsize
    _ ≤ (16 * 2 ^ (180 - δ)) * t := Nat.mul_le_mul_right _ hcoef
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hbudget
  rw [hR] at hwide ⊢
  apply (triplingDepthOneParent_iff_adjacentDescent hp k).mpr
  let c := 73 + 81 * k
  have hc : 2 ≤ c := by dsimp [c]; omega
  have htri : c % 81 = 37 ∨ c % 81 = 73 := Or.inr (by dsimp [c]; omega)
  have hraw : 21 * c < 2 ^ d * u := by dsimp [c]; omega
  obtain ⟨_, hle, htri'⟩ := triplingAdjacentTerminal_iteratedBounds j hc htri hdepth
  have hfold := triplingAdjacentDescent_iff_iterated hp hW hbelow j hc htri (by omega) hdepth
  exact hfold.mpr (triplingAdjacentGapTerminal_of_compatible hp hW hbin (htri'.elim Or.inr Or.inl)
    ((Nat.mul_le_mul_left 21 hle).trans_lt hraw) hbelow)

#print axioms triplingAdjacentGapTerminal_of_price
#print axioms triplingAgreement_of_lowerPhaseThirtyFour149DepthOneGapTerminalCovered

end CollatzConjecture
