import Collatz.Ledger.TriplingContractingLongMixed
import Collatz.Ledger.TriplingClockTwoObstructionTail

namespace CollatzConjecture

open Function

set_option maxHeartbeats 1600000

private theorem depthThreeMixed_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {k x y : ℕ} (he : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- At binary depths zero and one the phase-three pair reaches mixed labels
with the same clock on each arm. -/
theorem triplingDepthThree_mixedLandings {d k : ℕ} (hd : d = 0 ∨ d = 1) :
    shortcutStep^[d + 2] (2 ^ d * (4 * k + 3)) = 9 * k + 8 ∧
    shortcutStep^[d + 2] (9 * (2 ^ d * (4 * k + 3)) - 1) = 3 * (9 * k + 8) - 4 := by
  have hright : 3 * (9 * k + 8) - 4 = 20 + 27 * k := by omega
  rcases hd with rfl | rfl
  · constructor
    · rw [show 2 ^ 0 * (4 * k + 3) = 3 + 2 ^ 2 * k by ring, shortcutIterate_add_pow,
        show shortcutStep^[2] 3 = 8 by decide, show shortcutSlope 2 3 = 9 by decide]
      ring
    · rw [show 9 * (2 ^ 0 * (4 * k + 3)) - 1 = 26 + 2 ^ 2 * (9 * k) by omega,
        shortcutIterate_add_pow, show shortcutStep^[2] 26 = 20 by decide,
        show shortcutSlope 2 26 = 3 by decide, hright]
      ring
  · constructor
    · rw [show 2 ^ 1 * (4 * k + 3) = 6 + 2 ^ 3 * k by ring, shortcutIterate_add_pow,
        show shortcutStep^[3] 6 = 8 by decide, show shortcutSlope 3 6 = 9 by decide]
      ring
    · rw [show 9 * (2 ^ 1 * (4 * k + 3)) - 1 = 53 + 2 ^ 3 * (9 * k) by omega,
        shortcutIterate_add_pow, show shortcutStep^[3] 53 = 20 by decide,
        show shortcutSlope 3 53 = 3 by decide, hright]
      ring

def TriplingDepthThreeMixedReturnCovered (b : ℕ) : Prop :=
  ∃ d u : ℕ, (d = 0 ∨ d = 1) ∧ b = 2 ^ d * u ∧ u % 4 = 3 ∧
    (2 ^ 60 ∣ 3 * u - 1 ∨ (d = 1 ∧ 7163 < 45 * u ∧ 2 ^ 99 ∣ 45 * u - 7163))

/-- The long mixed return applies at either depth. The fifths return also
fits the raw price at depth one. -/
theorem triplingAgreement_of_depthThreeMixedReturnCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingDepthThreeMixedReturnCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨d, u, hd, hb, hu4, hguard⟩ := h
  let k := u / 4
  let z := 9 * k + 8
  have hu : u = 4 * k + 3 := by dsimp only [k]; omega
  obtain ⟨hl, hr⟩ := triplingDepthThree_mixedLandings (k := k) hd
  change shortcutStep^[d + 2] (2 ^ d * (4 * k + 3)) = z at hl
  change shortcutStep^[d + 2] (9 * (2 ^ d * (4 * k + 3)) - 1) = 3 * z - 4 at hr
  rw [← hu, ← hb] at hl hr
  have hpair : P z ↔ P (3 * z - 4) := by
    rcases hguard with hlong | ⟨hd1, hpos, hfifths⟩
    · obtain ⟨t, ht⟩ := hlong
      have hz : 2 < z := by dsimp only [z]; omega
      have hzu : 4 * (z - 2) = 3 * (3 * u - 1) := by clear * - hu; dsimp only [z]; omega
      have hpow : 2 ^ 58 ∣ z - 2 := by
        refine ⟨3 * t, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) ?_⟩
        rw [hzu, ht, show (2 : ℕ) ^ 60 = 4 * 2 ^ 58 by rfl]
        ring
      have hub : u ≤ b := by rcases hd with rfl | rfl <;> norm_num at hb <;> omega
      have hprice : z - 2 ≤ 4 * b := by clear * - hub hu; dsimp only [z]; omega
      exact triplingAgreement_of_mixedMinusFourLongBelow hp hW hz hpow hprice hbelow
    · obtain ⟨t, ht⟩ := hfifths
      have htpos : 0 < t := by
        by_contra! he
        rw [Nat.eq_zero_of_le_zero he, mul_zero] at ht
        clear * - ht hpos
        omega
      have hzPos : 1797 ≤ 5 * z := by clear * - hpos hu; dsimp only [z]; omega
      have hzu : 4 * (5 * z - 1797) = 45 * u - 7163 := by clear * - hpos hu; dsimp only [z]; omega
      have hsmall : 5 * z - 1797 = 2 ^ 97 * t := by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
        rw [hzu, ht, show (2 : ℕ) ^ 99 = 4 * 2 ^ 97 by rfl]
        ring
      have hy : 5 * z = 1797 + 2 ^ 97 * t := by clear * - hzPos hsmall; omega
      have hprice : 16 * z ≤ 27 * b + 20 := by
        rw [hd1, pow_one] at hb
        clear * - hu hb
        dsimp only [z]
        omega
      exact triplingAgreement_of_mixedFifths hp hW (by decide) htpos hprice hy hbelow
  exact (depthThreeMixed_label hp hl).trans (hpair.trans (depthThreeMixed_label hp hr).symm)

#print axioms triplingDepthThree_mixedLandings
#print axioms triplingAgreement_of_depthThreeMixedReturnCovered

end CollatzConjecture
