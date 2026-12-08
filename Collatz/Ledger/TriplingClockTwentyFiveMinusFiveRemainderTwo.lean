import Collatz.Ledger.TriplingLowerPhaseThirtyFour149DepthOneFold

namespace CollatzConjecture

open Function

private theorem clock25MinusFiveDonorLabel {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {x y clock : ℕ}
    (he : shortcutStep^[clock] x = y) : P x ↔ P y := by
  subst y
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A match at a positive ordinary reference extends to the full dyadic class.
The extra left clock compensates for the initial binary multiplier. -/
theorem triplingClockTwentyFiveMinusFive_powDonorIterate
    {N anchor t r k clock : ℕ} (href : 5 ≤ 2 ^ r * anchor)
    (hN : N = anchor + 2 ^ clock * t)
    (hjoin : shortcutStep^[clock + r] (2 ^ r * anchor - 5) =
      shortcutStep^[clock] (3 ^ k * anchor - 1))
    (hslope : shortcutSlope (clock + r) (2 ^ r * anchor - 5) =
      3 ^ k * shortcutSlope clock (3 ^ k * anchor - 1)) :
    shortcutStep^[clock + r] (2 ^ r * N - 5) = shortcutStep^[clock] (3 ^ k * N - 1) := by
  have hmulL : 2 ^ r * N = 2 ^ r * anchor + 2 ^ (clock + r) * t := by
    rw [hN, pow_add]
    ring
  have hL : 2 ^ r * N - 5 = (2 ^ r * anchor - 5) + 2 ^ (clock + r) * t := by
    rw [hmulL]
    omega
  have ha : 0 < anchor := Nat.pos_of_ne_zero (by intro he; simp [he] at href)
  have hRpos : 1 ≤ 3 ^ k * anchor := Nat.succ_le_of_lt (by positivity)
  have hmulR : 3 ^ k * N = 3 ^ k * anchor + 2 ^ clock * (3 ^ k * t) := by
    rw [hN]
    ring
  have hR : 3 ^ k * N - 1 = (3 ^ k * anchor - 1) + 2 ^ clock * (3 ^ k * t) := by
    rw [hmulR]
    omega
  simp only [hL, hR, shortcutIterate_add_pow, hjoin, hslope]
  ring

/-- The positive reference at five aligns the remainder-two label with the
next negative phase of the same cofactor. -/
theorem triplingClockTwentyFiveMinusFive_remainderTwoDonorIterate {N : ℕ}
    (hN : N % 2048 = 5) : shortcutStep^[13] (4 * N - 5) = shortcutStep^[11] (3 * N - 1) := by
  have hreplay : N = 5 + 2 ^ 11 * (N / 2048) := by
    rw [show (2 : ℕ) ^ 11 = 2048 by decide, ← hN]
    exact (Nat.mod_add_div N 2048).symm
  exact triplingClockTwentyFiveMinusFive_powDonorIterate (r := 2) (k := 1) (by decide)
    hreplay (by decide) (by decide)

/-- The donor is the phase one later than the normalization of `N - 1`. -/
theorem triplingClockTwentyFiveMinusFive_remainderTwoDonor {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {N : ℕ} (hN : N % 2048 = 5) :
    P (4 * N - 5) ↔ P (3 * N - 1) := by
  have he := triplingClockTwentyFiveMinusFive_remainderTwoDonorIterate hN
  exact (clock25MinusFiveDonorLabel hp he).trans
    (clock25MinusFiveDonorLabel hp (rfl : shortcutStep^[11] (3 * N - 1) = _)).symm

/-- At the earlier clocks the labels are adjacent throughout the eight-bit class. -/
theorem triplingClockTwentyFiveMinusFive_remainderTwoAdjacentIterates {N : ℕ}
    (hN : N % 256 = 5) :
    shortcutStep^[10] (4 * N - 5) = 4 + 243 * (N / 256) ∧
      shortcutStep^[8] (3 * N - 1) = 5 + 243 * (N / 256) := by
  let j := N / 256
  have hshape : N = 5 + 256 * j := by
    rw [← hN]
    exact (Nat.mod_add_div N 256).symm
  have hL : 4 * N - 5 = 15 + 2 ^ 10 * j := by rw [hshape]; norm_num; omega
  have hR : 3 * N - 1 = 14 + 2 ^ 8 * (3 * j) := by rw [hshape]; norm_num; omega
  change (shortcutStep^[10] (4 * N - 5) = 4 + 243 * j) ∧
    (shortcutStep^[8] (3 * N - 1) = 5 + 243 * j)
  constructor
  · rw [hL, shortcutIterate_add_pow, show shortcutStep^[10] 15 = 4 by decide,
      show shortcutSlope 10 15 = 243 by decide]
  · rw [hR, shortcutIterate_add_pow, show shortcutStep^[8] 14 = 5 by decide,
      show shortcutSlope 8 14 = 81 by decide]
    ring

/-- The adjacent pair uses any number of positive folds, then the even entry
uses any number of odd shortcuts before the common terminal phase. -/
def TriplingClockTwentyFiveMinusFiveRemainderTwoFree (N : ℕ) : Prop :=
  N % 256 = 5 ∧ ∃ j a y s t : ℕ, 0 < a ∧ 0 < t ∧
    4 + 243 * (N / 256) = 1 + 4 ^ j * a ∧
    1 + 3 ^ j * a = 2 * y ∧ y + 1 = 2 ^ s * t ∧ (3 ^ s * t) % 4 = 3

theorem triplingClockTwentyFiveMinusFive_remainderTwoDonorOfFree {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {N : ℕ}
    (hguard : TriplingClockTwentyFiveMinusFiveRemainderTwoFree N) :
    P (4 * N - 5) ↔ P (3 * N - 1) := by
  obtain ⟨hb, j, a, y, s, t, ha, ht, hshape, hfold, hrun, hphase⟩ := hguard
  obtain ⟨hL, hR⟩ := triplingClockTwentyFiveMinusFive_remainderTwoAdjacentIterates hb
  have hLlabel := clock25MinusFiveDonorLabel hp hL
  have hRlabel := clock25MinusFiveDonorLabel hp hR
  have hshape' : 5 + 243 * (N / 256) = 2 + 4 ^ j * a := by omega
  rw [hshape] at hLlabel
  rw [hshape'] at hRlabel
  obtain ⟨hLFold, hRFold⟩ := triplingAdjacentPositiveFoldLabels hp j a ha
  have hterm : P (1 + 3 ^ j * a) ↔ P (2 + 3 ^ j * a) := by
    rw [hfold, show 2 + 3 ^ j * a = 2 * y + 1 by omega]
    exact triplingAdjacentEven_of_gapThreePlusTwo hp (triplingGapThreePlusTwo_freeRun hp ht hrun hphase)
  exact hLlabel.trans (hLFold.trans (hterm.trans (hRFold.symm.trans hRlabel.symm)))

#print axioms triplingClockTwentyFiveMinusFive_powDonorIterate
#print axioms triplingClockTwentyFiveMinusFive_remainderTwoDonorIterate
#print axioms triplingClockTwentyFiveMinusFive_remainderTwoDonor
#print axioms triplingClockTwentyFiveMinusFive_remainderTwoAdjacentIterates
#print axioms triplingClockTwentyFiveMinusFive_remainderTwoDonorOfFree

end CollatzConjecture
