import Collatz.Ledger.TriplingDyadicCycleBudget

namespace CollatzConjecture

set_option exponentiation.threshold 1200

/-- At exact clock two the even phase uses the signed reference −3. -/
def triplingClockTwoEvenTailRows : List TriplingDyadicCycleRow := [
  ⟨3, 8, 45, ⟨.minusOne, 11, 1, 0, 0, 43⟩, ⟨.minusSeventeen, 53, 28, 38, 7, 35⟩⟩,
  ⟨3, 9, 83, ⟨.minusOne, 12, 1, 0, 0, 81⟩, ⟨.minusSeventeen, 92, 52, 71, 10, 71⟩⟩,
  ⟨3, 10, 83, ⟨.minusOne, 13, 1, 0, 0, 81⟩, ⟨.minusSeventeen, 93, 52, 71, 10, 71⟩⟩,
  ⟨3, 11, 83, ⟨.minusOne, 14, 1, 0, 0, 81⟩, ⟨.minusSeventeen, 94, 52, 71, 10, 71⟩⟩,
  ⟨3, 12, 83, ⟨.minusOne, 15, 1, 0, 0, 81⟩, ⟨.minusSeventeen, 95, 52, 71, 10, 71⟩⟩,
  ⟨3, 13, 129, ⟨.minusOne, 16, 1, 0, 0, 127⟩, ⟨.minusSeventeen, 142, 81, 126, 4, 120⟩⟩,
  ⟨3, 14, 129, ⟨.minusOne, 17, 1, 0, 0, 127⟩, ⟨.minusSeventeen, 143, 81, 126, 4, 120⟩⟩,
  ⟨3, 15, 129, ⟨.minusOne, 18, 1, 0, 0, 127⟩, ⟨.minusSeventeen, 144, 81, 126, 4, 120⟩⟩,
  ⟨3, 16, 129, ⟨.minusOne, 19, 1, 0, 0, 127⟩, ⟨.minusSeventeen, 145, 81, 126, 4, 120⟩⟩,
  ⟨3, 17, 145, ⟨.minusOne, 20, 1, 0, 0, 143⟩, ⟨.minusFive, 162, 90, 133, 5, 131⟩⟩,
  ⟨3, 18, 145, ⟨.minusOne, 21, 1, 0, 0, 143⟩, ⟨.minusFive, 163, 90, 133, 5, 131⟩⟩,
  ⟨3, 19, 213, ⟨.minusOne, 22, 1, 0, 0, 211⟩, ⟨.minusSeventeen, 232, 134, 203, 8, 201⟩⟩,
  ⟨3, 20, 213, ⟨.minusOne, 23, 1, 0, 0, 211⟩, ⟨.minusSeventeen, 233, 134, 203, 8, 201⟩⟩,
  ⟨3, 21, 129, ⟨.minusOne, 24, 1, 0, 0, 127⟩, ⟨.minusSeventeen, 150, 81, 126, 4, 120⟩⟩,
  ⟨3, 22, 129, ⟨.minusOne, 25, 1, 0, 0, 127⟩, ⟨.minusSeventeen, 151, 81, 126, 4, 120⟩⟩,
  ⟨3, 23, 129, ⟨.minusOne, 26, 1, 0, 0, 127⟩, ⟨.minusSeventeen, 152, 81, 126, 4, 120⟩⟩,
  ⟨3, 24, 129, ⟨.minusOne, 27, 1, 0, 0, 127⟩, ⟨.minusSeventeen, 153, 81, 126, 4, 120⟩⟩,
  ⟨3, 25, 164, ⟨.minusOne, 28, 1, 0, 0, 162⟩, ⟨.minusFive, 189, 102, 151, 5, 149⟩⟩,
  ⟨3, 26, 164, ⟨.minusOne, 29, 1, 0, 0, 162⟩, ⟨.minusFive, 190, 102, 151, 5, 149⟩⟩,
  ⟨3, 27, 164, ⟨.minusOne, 30, 1, 0, 0, 162⟩, ⟨.minusFive, 191, 102, 151, 5, 149⟩⟩,
  ⟨3, 28, 164, ⟨.minusOne, 31, 1, 0, 0, 162⟩, ⟨.minusFive, 192, 102, 151, 5, 149⟩⟩,
  ⟨3, 29, 297, ⟨.minusOne, 32, 1, 0, 0, 295⟩, ⟨.minusSeventeen, 326, 187, 291, 5, 286⟩⟩,
  ⟨3, 30, 297, ⟨.minusOne, 33, 1, 0, 0, 295⟩, ⟨.minusSeventeen, 327, 187, 291, 5, 286⟩⟩,
  ⟨3, 31, 389, ⟨.minusOne, 34, 1, 0, 0, 387⟩, ⟨.minusFive, 420, 244, 364, 5, 362⟩⟩,
  ⟨3, 32, 389, ⟨.minusOne, 35, 1, 0, 0, 387⟩, ⟨.minusFive, 421, 244, 364, 5, 362⟩⟩,
  ⟨3, 33, 389, ⟨.minusOne, 36, 1, 0, 0, 387⟩, ⟨.minusFive, 422, 244, 364, 5, 362⟩⟩,
  ⟨3, 34, 389, ⟨.minusOne, 37, 1, 0, 0, 387⟩, ⟨.minusFive, 423, 244, 364, 5, 362⟩⟩,
  ⟨3, 35, 271, ⟨.minusOne, 38, 1, 0, 0, 269⟩, ⟨.minusOne, 306, 168, 0, 0, 170⟩⟩,
  ⟨3, 36, 271, ⟨.minusOne, 39, 1, 0, 0, 269⟩, ⟨.minusOne, 307, 168, 0, 0, 170⟩⟩,
  ⟨3, 37, 297, ⟨.minusOne, 40, 1, 0, 0, 295⟩, ⟨.minusSeventeen, 334, 187, 291, 5, 286⟩⟩,
  ⟨3, 38, 297, ⟨.minusOne, 41, 1, 0, 0, 295⟩, ⟨.minusSeventeen, 335, 187, 291, 5, 286⟩⟩,
  ⟨3, 39, 297, ⟨.minusOne, 42, 1, 0, 0, 295⟩, ⟨.minusSeventeen, 336, 187, 291, 5, 286⟩⟩
]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
set_option exponentiation.threshold 1200 in
private theorem triplingClockTwoEvenTailRows_certified :
    ∀ r ∈ triplingClockTwoEvenTailRows, r.certified := by decide

def TriplingClockTwoEvenTailCovered (b : ℕ) : Prop :=
  ∃ r ∈ triplingClockTwoEvenTailRows, ∃ t, 0 < t ∧ r.target.value t = b

theorem triplingAgreement_of_clockTwoEvenTailCovered {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {b : ℕ} (h : TriplingClockTwoEvenTailCovered b)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨r, hr, t, ht, rfl⟩ := h
  obtain ⟨hl, hr, hw⟩ := triplingClockTwoEvenTailRows_certified r hr
  exact triplingAgreement_of_dyadicCycleBudget hp hW r.left r.right ht hl hr hw hbelow

/-- The parity of the upper phase fixes the canonical signed cofactor residue. -/
def triplingClockTwoAnchor (D : ℕ) : ℕ := if Even D then 3 else 1

private theorem triplingClockTwo_powModEight (D : ℕ) :
    (3 ^ D : ℕ) % 8 = if Even D then 1 else 3 := by
  induction D with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases hk : Even k
    · have hnext : ¬ Even (k + 1) := by rw [Nat.even_iff] at hk ⊢; omega
      simp [hk, hnext]
    · have hnext : Even (k + 1) := by rw [Nat.even_iff] at hk ⊢; omega
      simp [hk, hnext]

theorem triplingClockTwo_dvd_addAnchor {D u v : ℕ} (hv : Odd v)
    (hshape : 3 ^ D * u = 1 + 4 * v) :
    8 ∣ u + triplingClockTwoAnchor D := by
  have hc := congrArg (· % 8) hshape
  rw [Nat.mul_mod, triplingClockTwo_powModEight, Nat.add_mod, Nat.mul_mod 4 v] at hc
  rw [Nat.dvd_iff_mod_eq_zero]
  have hv' := Nat.odd_iff.mp hv
  have hv8 : v % 8 % 2 = 1 := by omega
  by_cases hD : Even D
  · simp only [hD, ite_true, one_mul, triplingClockTwoAnchor, Nat.mod_mod] at hc ⊢
    omega
  · simp only [hD, ite_false, triplingClockTwoAnchor] at hc ⊢
    omega

private theorem canonicalRows_odd :
    ∀ d : Fin 40, 10 ≤ d.val →
      ∃ r ∈ triplingShortDyadicCycleRows, r.depth = d.val ∧ r.anchor = 1 ∧ r.lift ≤ 389 := by
  decide

private theorem canonicalRows_even :
    ∀ d : Fin 40, 10 ≤ d.val →
      ∃ r ∈ triplingClockTwoEvenTailRows, r.depth = d.val ∧ r.anchor = 3 ∧ r.lift ≤ 389 := by
  decide

private theorem canonicalRow_value {r : TriplingDyadicCycleRow} {d u a : ℕ}
    (hd : r.depth = d) (ha : r.anchor = a) (ha0 : 0 < a)
    (hlift : r.lift ≤ 389) (hu : 2 ^ 389 ∣ u + a) :
    ∃ t : ℕ, 0 < t ∧ r.target.value t = 2 ^ d * u := by
  obtain ⟨t, ht⟩ := (Nat.pow_dvd_pow 2 hlift).trans hu
  have ht0 : 0 < t := by
    by_contra! hzero
    have hz : t = 0 := by omega
    simp only [hz, mul_zero] at ht
    omega
  refine ⟨t, ht0, ?_⟩
  dsimp [TriplingDyadicCycleRow.target, TriplingSignedLift.value, TriplingSignedLift.stride]
  rw [ha, hd, pow_add, mul_one, mul_assoc, ← ht, ← Nat.mul_sub]
  congr 1
  omega

/-- One binary cutoff handles the canonical signed tail of both phases at every
depth from 10 through 39. There is no restriction on the remaining cofactor. -/
theorem triplingAgreement_of_clockTwoCanonicalLongTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hW : TriplingRaisedWeightCompatible W)
    {d D u : ℕ} (hd : 10 ≤ d) (hmax : d < 40)
    (hu : 2 ^ 389 ∣ u + triplingClockTwoAnchor D)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  by_cases hD : Even D
  · obtain ⟨r, hr, hrd, hra, hrl⟩ := canonicalRows_even ⟨d, hmax⟩ hd
    have hu' : 2 ^ 389 ∣ u + 3 := by simpa [triplingClockTwoAnchor, hD] using hu
    obtain ⟨t, ht, hvalue⟩ := canonicalRow_value hrd hra (by decide) hrl hu'
    exact triplingAgreement_of_clockTwoEvenTailCovered hp hW ⟨r, hr, t, ht, hvalue⟩ hbelow
  · obtain ⟨r, hr, hrd, hra, hrl⟩ := canonicalRows_odd ⟨d, hmax⟩ hd
    have hu' : 2 ^ 389 ∣ u + 1 := by simpa [triplingClockTwoAnchor, hD] using hu
    obtain ⟨t, ht, hvalue⟩ := canonicalRow_value hrd hra (by decide) hrl hu'
    exact triplingAgreement_of_shortDyadicCycleCovered hp hW ⟨r, hr, t, ht, hvalue⟩ hbelow

#print axioms triplingClockTwo_dvd_addAnchor
#print axioms triplingAgreement_of_clockTwoEvenTailCovered
#print axioms triplingAgreement_of_clockTwoCanonicalLongTail

end CollatzConjecture
