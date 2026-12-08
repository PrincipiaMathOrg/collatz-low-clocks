import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.GapTwoHardEvenPhysical

/-! The entire odd-width tail of the depth-zero tied family at the original rank.
The two ordinary donors are K and 2*K-1. The imported interval theorem pays both.
The comparison needs no parent congruence or cofactor parity assumption.
On the tied branch the cofactor is odd and the admitted parent is 163 modulo 288.
The smaller odd widths and the even-width case are not settled here. -/

namespace CollatzConjecture.TriplingTiedDepthZeroOddTail


open Function

/-- Both arms follow the same two-step affine pattern for variable lengths. -/
theorem orbits (j t : ℕ) (hj : 2 ≤ j) :
    let U := 3 + 8 * 4 ^ j * t
    let K := 1 + 3 ^ (j + 1) * t
    shortcutStep^[2*j+3] U = K ∧
      shortcutStep^[2*j+3] (9*U-1) = 3*K-1 ∧ shortcutStep (2*K-1) = 3*K-1 := by
  obtain ⟨q, hq⟩ : ∃ q : ℕ, j = q + 2 := ⟨j-2, by omega⟩
  subst j
  dsimp only
  have p4 : shortcutStep^[4] (3 + 8*4^(q+2)*t) = 9*(4^(q+1)*(2*t))+2 := by
    rw [show 3+8*4^(q+2)*t = 3+2^4*(8*4^q*t) by rw [pow_add]; ring,
      shortcutIterate_add_pow, show shortcutStep^[4] 3 = 2 by decide,
      show shortcutSlope 4 3 = 9 by decide, pow_succ]
    ring
  have p7 : shortcutStep^[7] (9*(3+8*4^(q+2)*t)-1) = 9*(4^q*(9*t))+2 := by
    rw [show 9*(3+8*4^(q+2)*t)-1 = 26+2^7*(9*4^q*t) by
      rw [show 9*(3+8*4^(q+2)*t) = 27+2^7*(9*4^q*t) by rw [pow_add]; ring]; omega,
      shortcutIterate_add_pow, show shortcutStep^[7] 26 = 2 by decide,
      show shortcutSlope 7 26 = 9 by decide]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [show 2*(q+2)+3 = 1+(2*(q+1)+4) by omega,
      iterate_add_apply, iterate_one, iterate_add_apply, p4,
      shortcut_gapTwo_positiveEvenPeriods]
    rw [show 9*(3^(q+1)*(2*t))+2 = 2*(1+3^(q+2+1)*t) by simp only [pow_succ]; ring,
      shortcutStep, ite_eq_left (even_two_mul _)]
    omega
  · rw [show 2*(q+2)+3 = 2*q+7 by omega, iterate_add_apply, p7,
      shortcut_gapTwo_positiveEvenPeriods]
    rw [show 3*(1+3^(q+2+1)*t) = 3+9*(3^q*(9*t)) by simp only [pow_succ]; ring]
    omega
  · generalize 3^(q+2+1)*t = m
    rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega



/-- On every odd-width tail the ordinary donor is strictly below the original interval price. -/
theorem price (j t : ℕ) (hj : 12 ≤ j) (ht : 1 ≤ t) :
    38 * (2 * (1 + 3 ^ (j + 1) * t) - 1) < 3 + 8 * 4 ^ j * t := by
  have margin : 228 * 3 ^ j + 36 ≤ 8 * 4 ^ j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j _ ih =>
      simp only [pow_succ]
      omega
  have scaled := Nat.mul_le_mul_right t margin
  rw [Nat.add_mul] at scaled
  have donor : 2 * (1 + 3 ^ (j + 1) * t) - 1 = 1 + 2 * (3 ^ (j + 1) * t) := by omega
  rw [donor, pow_succ]
  have form : 38 * (1 + 2 * (3 ^ j * 3 * t)) = 38 + 228 * 3 ^ j * t := by ring
  omega

/-- The leading coefficient has the opposite sign at every smaller index. -/
theorem coefficient_below_cutoff (j : ℕ) (hj : j < 12) : 8 * 4 ^ j < 228 * 3 ^ j :=
  (show ∀ i : Fin 12, 8 * 4 ^ (i : ℕ) < 228 * 3 ^ (i : ℕ) from by decide) ⟨j, hj⟩

private theorem labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {l x y : ℕ} (h : shortcutStep^[l] x = y) : P x ↔ P y := by
  subst y
  induction l generalizing x with
  | zero => rfl
  | succ l ih =>
    rw [iterate_succ_apply]
    exact (hp x).trans ih

/-- A single original-budget comparison for every positive cofactor and j >= 12. -/
theorem agreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j t : ℕ) (hj : 12 ≤ j) (ht : 1 ≤ t)
    (below : TriplingAgreementBelowWith W P (3 + 8 * 4 ^ j * t)) :
    P (3 + 8 * 4 ^ j * t) ↔ P (9 * (3 + 8 * 4 ^ j * t) - 1) := by
  let U := 3 + 8 * 4 ^ j * t
  let K := 1 + 3 ^ (j + 1) * t
  have hk : 0 < K := by dsimp [K]; omega
  obtain ⟨lo, hi, one⟩ := orbits j t (by omega)
  have fee := price j t hj ht
  change 38 * (2 * K - 1) < U at fee
  have hle := (extendedTriplingWeight_ge U).trans (hw.1 U)
  have small := fee.trans_le hle
  have a := TriplingInitialInterval38.initial_interval hp hw below hk
    (show 38 * K < W U by omega)
  have b := TriplingInitialInterval38.initial_interval hp hw below
    (show 0 < 2 * K - 1 by omega) small
  have step := hp (2 * K - 1)
  rw [one] at step
  exact (labels hp lo).trans (a.trans (b.symm.trans (step.trans (labels hp hi).symm)))

/-- Every odd width at least 27 is covered, with no restriction on its positive cofactor. -/
theorem agreement_of_odd_width {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (s t : ℕ) (hs : Odd s) (large : 27 ≤ s) (ht : 1 ≤ t)
    (below : TriplingAgreementBelowWith W P (3 + 2 ^ s * t)) :
    P (3 + 2 ^ s * t) ↔ P (9 * (3 + 2 ^ s * t) - 1) := by
  obtain ⟨r, hr⟩ := hs
  have index : 12 ≤ r - 1 := by omega
  have shape : s = 2 * (r - 1) + 3 := by omega
  have power : (2 : ℕ) ^ s = 8 * 4 ^ (r - 1) := by
    rw [shape, pow_add, pow_mul]
    norm_num
    ring
  rw [power] at below ⊢
  exact agreement hp hw (r - 1) t index ht below

#print axioms orbits
#print axioms price
#print axioms coefficient_below_cutoff
#print axioms agreement
#print axioms agreement_of_odd_width

end CollatzConjecture.TriplingTiedDepthZeroOddTail
