import Collatz.Ledger.TriplingLowerPositiveAffine
import Collatz.Ledger.GapTwoDyadicAdaptive

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 700

private theorem phaseThirtyFour_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- One of the two consecutive ternary comparisons merges freely after the same initial odd run. -/
theorem triplingTernaryMiddle_fromBase {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {n : ℕ} (hn : 0 < n)
    (houter : P (n - 1) ↔ P (9 * n - 1)) : P (n - 1) ↔ P (3 * n - 1) := by
  obtain ⟨h, z, hnshape, hz⟩ := adaptive_exists_odd_part n hn
  let v := 3 ^ h * z
  have hlink (a : ℕ) (ha : 0 < a) : P (a * n - 1) ↔ P (a * v - 1) := by
    have he : shortcutStep^[h] (a * n - 1) = a * v - 1 := by
      rw [hnshape, mul_left_comm a]
      dsimp only [v]
      rw [mul_left_comm a]
      exact adaptive_odd_shift h (a * z) (Nat.mul_pos ha hz.pos)
    exact phaseThirtyFour_label hp he
  have hv : Odd v := by
    dsimp only [v]
    exact ((by decide : Odd 3).pow).mul hz
  have hfirst : P (n - 1) ↔ P (v - 1) := by simpa only [one_mul] using hlink 1 (by decide)
  by_cases hfree : v % 4 = 3
  · exact hfirst.trans ((adaptive_free_phase hp hfree).trans (hlink 3 (by decide)).symm)
  · have hv4 : (v % 4) % 2 = 1 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
      exact Nat.odd_iff.mp hv
    have hf1 : v % 4 = 1 := by omega
    have hf3 : (3 * v) % 4 = 3 := by
      rw [Nat.mul_mod, hf1]
    have h := adaptive_free_phase hp hf3
    rw [show 3 * (3 * v) = 9 * v by ring] at h
    exact houter.trans ((hlink 9 (by decide)).trans (h.symm.trans (hlink 3 (by decide)).symm))

theorem triplingTernaryMiddle_of_outerAgreement {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {n : ℕ} (hn : 0 < n)
    (houter : P (3 * n - 1) ↔ P (27 * n - 1)) :
    P (3 * n - 1) ↔ P (9 * n - 1) := by
  have h := triplingTernaryMiddle_fromBase hp (n := 3 * n) (by positivity) (by
    simpa only [show 9 * (3 * n) = 27 * n by ring] using houter)
  simpa only [show 3 * (3 * n) = 9 * n by ring] using h

/-- The first checkpoint of the width-indexed phase-34 suffix. -/
def triplingLowerPhaseThirtyFourSuffix (B δ : ℕ) : TriplingLowerAffineForm :=
  if B = 150 then ⟨191902741, 3 ^ (112 - δ)⟩
  else ⟨2 ^ (152 - B) * 143927056, 3 ^ (113 - δ)⟩

private def phaseThirtyFourOmega (B δ : ℕ) : TriplingLowerAffineForm :=
  if B = 150 then ⟨1727124677, 3 ^ (114 - δ)⟩ else ⟨2590687016, 3 ^ (115 - δ)⟩

private def phaseThirtyFourPath (B δ : ℕ) : List TriplingLowerAffineStep :=
  [⟨⟨2019411208, 2 ^ (B - 126) * 3 ^ (99 - δ)⟩, true, 0, B - 126, false⟩,
   ⟨⟨1795032190, 2 ^ (B - 123) * 3 ^ (97 - δ)⟩, false, B - 126, B - 123, false⟩]

private theorem phaseThirtyFourPath_valid {B δ : ℕ} (hB : B = 150 ∨ B = 151) (hδ : δ ≤ 1) :
    triplingLowerAffineCheck (2 ^ (B + 31 - δ)) (phaseThirtyFourOmega B δ) (B - 123) 0
      (triplingLowerPhaseThirtyFourSuffix B δ) (phaseThirtyFourPath B δ) = true := by
  rcases hB with rfl | rfl <;> rcases (show δ = 0 ∨ δ = 1 by omega) with rfl | rfl <;> decide

/-- The phase-34 comparison at the width-151 checkpoint holds on the entire odd cofactor progression. -/
theorem triplingLowerPhaseThirtyFour_checkpoint {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hbudget : 2 ^ (182 - δ) * t ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (863562338 + 3 ^ (114 - δ) * t) ↔ P (287854112 + 3 ^ (113 - δ) * t) := by
  let n := 95951371 + 3 ^ (112 - δ) * t
  have h3 : 3 * n - 1 = 287854112 + 3 ^ (113 - δ) * t := by
    dsimp only [n]
    rw [show 113 - δ = (112 - δ) + 1 by omega, pow_succ, mul_right_comm]
    omega
  have h9 : 9 * n - 1 = 863562338 + 3 ^ (114 - δ) * t := by
    dsimp only [n]
    rw [show 114 - δ = (112 - δ) + 2 by omega, pow_add 3 (112 - δ) 2,
      show (3 : ℕ) ^ 2 = 9 by decide, mul_right_comm]
    omega
  have h27 : 27 * n - 1 = 2590687016 + 3 ^ (115 - δ) * t := by
    dsimp only [n]
    rw [show 115 - δ = (112 - δ) + 3 by omega, pow_add 3 (112 - δ) 3,
      show (3 : ℕ) ^ 3 = 27 by decide, mul_right_comm]
    omega
  have ho := triplingLowerAffinePath_labels hp hW (phaseThirtyFourPath_valid (Or.inr rfl) hδ) ht hbudget hbelow
  change (P (287854112 + 3 ^ (113 - δ) * t) ↔ P (2590687016 + 3 ^ (115 - δ) * t)) at ho
  rw [← h3, ← h27] at ho
  simpa only [h3, h9] using (triplingTernaryMiddle_of_outerAgreement hp (by dsimp only [n]; omega) ho).symm

/-- One earlier synchronized clock gives the same type of ternary comparison at width 150. -/
theorem triplingLowerPhaseThirtyFour_checkpoint150 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b δ t : ℕ} (hδ : δ ≤ 1) (ht : 0 < t) (hbudget : 2 ^ (181 - δ) * t ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (575708225 + 3 ^ (113 - δ) * t) ↔ P (191902741 + 3 ^ (112 - δ) * t) := by
  let n := 191902742 + 3 ^ (112 - δ) * t
  have h1 : n - 1 = 191902741 + 3 ^ (112 - δ) * t := by dsimp only [n]; omega
  have h3 : 3 * n - 1 = 575708225 + 3 ^ (113 - δ) * t := by
    dsimp only [n]
    rw [show 113 - δ = (112 - δ) + 1 by omega, pow_succ, mul_right_comm]
    omega
  have h9 : 9 * n - 1 = 1727124677 + 3 ^ (114 - δ) * t := by
    dsimp only [n]
    rw [show 114 - δ = (112 - δ) + 2 by omega, pow_add 3 (112 - δ) 2,
      show (3 : ℕ) ^ 2 = 9 by decide, mul_right_comm]
    omega
  have ho := triplingLowerAffinePath_labels hp hW (phaseThirtyFourPath_valid (Or.inl rfl) hδ) ht hbudget hbelow
  change (P (191902741 + 3 ^ (112 - δ) * t) ↔ P (1727124677 + 3 ^ (114 - δ) * t)) at ho
  rw [← h1, ← h9] at ho
  simpa only [h1, h3] using (triplingTernaryMiddle_fromBase hp (by dsimp only [n]; omega) ho).symm

#print axioms triplingTernaryMiddle_fromBase
#print axioms triplingTernaryMiddle_of_outerAgreement
#print axioms triplingLowerPhaseThirtyFour_checkpoint
#print axioms triplingLowerPhaseThirtyFour_checkpoint150

end CollatzConjecture
