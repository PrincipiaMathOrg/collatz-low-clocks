import Collatz.Ledger.ProtectedShortcutClocks

/-! A lower bound on the positive-anchor clock near the `-1` shell. -/

namespace CollatzConjecture.SingleHeightAnchorClock

open Function

/-- The first visit to `1` must outlast the all-odd prefix and the subsequent halving bound. -/
theorem clock_lower_bound {d u clock : ℕ} (height : 2 ≤ d) (positive : 0 < u)
    (hit : shortcutStep^[clock] (2 ^ d * u - 1) = 1) :
    d ≤ clock ∧ 3 ^ d * u - 1 ≤ 2 ^ (clock - d) := by
  have anchor : 2 ^ d * u - 1 + 1 = 2 ^ d * u :=
    Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos (Nat.two_pow_pos d) positive))
  have oddPrefix : AllOddShortcutPrefix d (2 ^ d * u - 1) :=
    allOddShortcutPrefix_of_dvd_add_one (by rw [anchor]; exact dvd_mul_right _ _)
  have past : d ≤ clock := by
    by_contra! early
    have shorter : AllOddShortcutPrefix clock (2 ^ d * u - 1) :=
      fun i hi => oddPrefix i (hi.trans early)
    have earlyHit := shortcutIterate_add_one_of_allOdd shorter
    rw [hit, anchor] at earlyHit
    have compare := Nat.mul_le_mul_right (2 ^ d * u)
      (Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 3) clock)
    have small := Nat.le_of_mul_le_mul_left
      (compare.trans_eq earlyHit.symm) (Nat.two_pow_pos clock)
    have large : 4 ≤ 2 ^ d * u := by
      calc
        4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) height
        _ ≤ 2 ^ d * u := Nat.le_mul_of_pos_right _ positive
    omega
  refine ⟨past, ?_⟩
  have prefixEnd := shortcutIterate_add_one_of_allOdd oddPrefix
  rw [anchor, show 3 ^ d * (2 ^ d * u) = 2 ^ d * (3 ^ d * u) by ring] at prefixEnd
  have endPlusOne := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ d) prefixEnd
  have exit : shortcutStep^[d] (2 ^ d * u - 1) = 3 ^ d * u - 1 := by omega
  have rest : shortcutStep^[clock - d] (3 ^ d * u - 1) = 1 := by
    rwa [← exit, ← iterate_add_apply, Nat.sub_add_cancel past]
  have bound := shortcutSlope_mul_le_shortcutIterate (clock - d) (3 ^ d * u - 1)
  rw [rest, mul_one] at bound
  exact (Nat.le_mul_of_pos_left _ (shortcutSlope_pos _ _)).trans bound

/-- The first member of a shell cannot admit the lower-arm witness of `InAnchorTower`.
The proof uses the six-step margin in that predicate and no price inequality. -/
theorem no_anchor_below_shell_period {j t a A g w : ℕ} (height : 2 ≤ j)
    (small : t < 2 ^ (j + 1)) (shell : 2 ^ j ∣ 9 * t + 4) (cofactor : 0 < w)
    (hit : shortcutStep^[A] a = 1) (margin : A + 6 ≤ g)
    (lift : 35 + 81 * t = a + 2 ^ g * w) : False := by
  let d := min j g
  have depth : 2 ≤ d := Nat.le_min.mpr ⟨height, by omega⟩
  have fromShell : 2 ^ d ∣ 9 * t + 4 :=
    (Nat.pow_dvd_pow 2 (Nat.min_le_left j g)).trans shell
  have perturbation : 2 ^ d ∣ 2 ^ g * w :=
    dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (Nat.min_le_right j g)) w
  have both : 2 ^ d ∣ (a + 1) + 2 ^ g * w := by
    rw [show (a + 1) + 2 ^ g * w = 9 * (9 * t + 4) by omega]
    exact dvd_mul_of_dvd_right fromShell 9
  obtain ⟨u, factor⟩ := (Nat.dvd_add_iff_left perturbation).mpr both
  have positive : 0 < u := by
    by_contra! zero
    have u_zero : u = 0 := by omega
    simp [u_zero] at factor
  have representation : a = 2 ^ d * u - 1 := by omega
  rw [representation] at hit
  obtain ⟨past, lower⟩ := clock_lower_bound depth positive hit
  have d_eq : d = j := by
    have j_le : j ≤ g := by
      by_contra! h
      have d_eq_g : d = g := Nat.min_eq_right h.le
      omega
    exact Nat.min_eq_left j_le
  have expanded : 9 ≤ 3 ^ d * u :=
    (Nat.pow_le_pow_right (by decide : (0 : ℕ) < 3) depth).trans
      (Nat.le_mul_of_pos_right _ positive)
  have power : 2 ^ 3 ≤ 2 ^ (A - d) := by norm_num; omega
  have more := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp power
  have large : 2 ^ (j + 1) * 256 ≤ 2 ^ g := calc
    _ = (2 : ℕ) ^ (j + 1 + 8) := (pow_add 2 (j + 1) 8).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have minCo : 2 ^ g ≤ 2 ^ g * w := Nat.le_mul_of_pos_right _ cofactor
  have periodPositive : 0 < (2 : ℕ) ^ (j + 1) := Nat.two_pow_pos _
  omega

#print axioms clock_lower_bound
#print axioms no_anchor_below_shell_period

end CollatzConjecture.SingleHeightAnchorClock
