import Collatz.Ledger.AllOddExitSwitch

/-! Paired returns for the even-base comparison at the ternary center `-1/512`. -/

namespace CollatzConjecture

open Function

private theorem pairedReturn_allOdd (j t : ℕ) (ht : 0 < t) :
    shortcutStep^[j] (2 ^ j * t - 1) = 3 ^ j * t - 1 := by
  have hp : 0 < 2 ^ j * t := by positivity
  have hn : 2 ^ j * t - 1 + 1 = 2 ^ j * t := Nat.sub_add_cancel hp
  have hpre : AllOddShortcutPrefix j (2 ^ j * t - 1) :=
    allOddShortcutPrefix_of_dvd_add_one (by rw [hn]; exact dvd_mul_right _ _)
  have h := shortcutIterate_add_one_of_allOdd hpre
  rw [hn, show 3 ^ j * (2 ^ j * t) = 2 ^ j * (3 ^ j * t) by ring] at h
  have he := Nat.eq_of_mul_eq_mul_left (by positivity : (0 : ℕ) < 2 ^ j) h
  omega

/-- The two arms of the comparison based at `2^(j+3)*t-1` reach `z` and
`9*z+1` after the same clock when `3^(j+4)*t = 512*z+1`. -/
theorem gapTwo_pairedReturn_endpoints {j t z : ℕ} (ht : 0 < t)
    (hz : 3 ^ (j + 4) * t = 512 * z + 1) :
    shortcutStep^[j + 12] (2 ^ (j + 3) * t - 1) = z ∧
      shortcutStep^[j + 12] (9 * (2 ^ (j + 3) * t - 1) + 1) = 9 * z + 1 := by
  let a := 3 ^ (j + 2) * t
  have ha : 9 * a = 512 * z + 1 := by
    rw [← hz]
    dsimp only [a]
    rw [show j + 4 = (j + 2) + 2 by omega, pow_add]
    ring
  let q := 57 * z - a
  have hrep : a = 57 + 512 * q := by dsimp only [q]; omega
  have hq : z = 1 + 9 * q := by omega
  have hleft : shortcutStep^[j + 3] (2 ^ (j + 3) * t - 1) = 170 + 512 * (3 * q) := by
    rw [pairedReturn_allOdd (j + 3) t ht,
      show 3 ^ (j + 3) * t = 3 * a by
        dsimp only [a]; rw [show j + 3 = (j + 2) + 1 by omega, pow_succ]; ring, hrep]
    omega
  have hform : 9 * (2 ^ (j + 3) * t - 1) + 1 = 0 + 2 ^ 3 * (2 ^ j * (9 * t) - 1) := by
    have hb : 0 < 2 ^ j * t := by positivity
    rw [pow_add,
      show 2 ^ j * 2 ^ 3 * t = 8 * (2 ^ j * t) by ring,
      show 2 ^ j * (9 * t) = 9 * (2 ^ j * t) by ring]
    norm_num
    omega
  have hright : shortcutStep^[j + 3] (9 * (2 ^ (j + 3) * t - 1) + 1) = 56 + 512 * q := by
    rw [iterate_add_apply, hform, shortcutIterate_add_pow,
      show shortcutStep^[3] 0 = 0 by decide, show shortcutSlope 3 0 = 1 by decide,
      zero_add, one_mul, pairedReturn_allOdd j (9 * t) (by positivity),
      show 3 ^ j * (9 * t) = a by dsimp only [a]; rw [pow_add]; ring, hrep]
    omega
  constructor
  · rw [show j + 12 = 9 + (j + 3) by omega, iterate_add_apply, hleft,
      show (512 : ℕ) = 2 ^ 9 by decide, shortcutIterate_add_pow,
      show shortcutStep^[9] 170 = 1 by decide, show shortcutSlope 9 170 = 3 by decide, hq]
    ring
  · rw [show j + 12 = 9 + (j + 3) by omega, iterate_add_apply, hright,
      show (512 : ℕ) = 2 ^ 9 by decide, shortcutIterate_add_pow,
      show shortcutStep^[9] 56 = 10 by decide, show shortcutSlope 9 56 = 81 by decide, hq]
    ring

private theorem pairedReturn_power_lt {j : ℕ} (hj : 10 ≤ j) :
    (2 : ℕ) ^ (j + 12) < 3 ^ (j + 4) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show 10 + k + 12 = 22 + k by omega, show 10 + k + 4 = 14 + k by omega,
    pow_add, pow_add]
  exact (Nat.mul_lt_mul_of_pos_right (by decide : (2 : ℕ) ^ 22 < 3 ^ 14)
    (by positivity : 0 < (2 : ℕ) ^ k)).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 3) k))

/-- A paired return at sufficient ternary valuation has an admissible
strictly smaller source when its normalized cofactor has the indicated phase. -/
theorem gapTwo_pairedReturn_hasSmaller {j t z : ℕ} (hj : 10 ≤ j) (ht : 0 < t)
    (hz : 3 ^ (j + 4) * t = 512 * z + 1) (hphase : (2 ^ (j + 3) * t) % 3 = 2) :
    ∃ v : ℕ, v < z ∧ v % 3 = 1 ∧
      shortcutStep^[j + 12] v = z ∧ shortcutStep^[j + 12] (9 * v + 1) = 9 * z + 1 := by
  let v := 2 ^ (j + 3) * t - 1
  have hlt := Nat.mul_lt_mul_of_pos_right (pairedReturn_power_lt hj) ht
  rw [hz, show 2 ^ (j + 12) * t = 512 * (2 ^ (j + 3) * t) by
    rw [show j + 12 = (j + 3) + 9 by omega, pow_add]; ring] at hlt
  have hvlt : v < z := by dsimp only [v]; omega
  have hvphase : v % 3 = 1 := by dsimp only [v]; omega
  obtain ⟨hL, hR⟩ := gapTwo_pairedReturn_endpoints ht hz
  exact ⟨v, hvlt, hvphase, hL, hR⟩

/-- The paired return excludes this phase of the center `-1/512` at a least
mismatch for the normalized even-base comparison. -/
theorem gapTwo_pairedReturn_iff_of_smaller {j t z : ℕ} (hj : 10 ≤ j) (ht : 0 < t)
    (hz : 3 ^ (j + 4) * t = 512 * z + 1) (hphase : (2 ^ (j + 3) * t) % 3 = 2)
    (hsmall : ∀ v < z, v % 3 = 1 → (HasBoundedOrbit v ↔ HasBoundedOrbit (9 * v + 1))) :
    HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 1) := by
  obtain ⟨v, hv, hp, hL, hR⟩ := gapTwo_pairedReturn_hasSmaller hj ht hz hphase
  have hL' := hasBoundedOrbit_iff_of_commonShortcutEndpoint (u := 0)
    (by simpa only [iterate_zero, id_eq] using hL)
  have hR' := hasBoundedOrbit_iff_of_commonShortcutEndpoint (u := 0)
    (by simpa only [iterate_zero, id_eq] using hR)
  exact hL'.symm.trans ((hsmall v hv hp).trans hR')

/-- Replaying the negative reference pair `(-6,-53)` provides the other
phase at the same center. The proof uses positive representatives of the
two finite parity words. -/
theorem gapTwo_pairedReturn_complementEndpoints {j t z : ℕ} (ht : 0 < t)
    (hz : 3 ^ (j + 9) * t = 512 * z + 1) :
    shortcutStep^[j + 21] (2 ^ (j + 12) * t - 6) = z ∧
      shortcutStep^[j + 21] (9 * (2 ^ (j + 12) * t - 6) + 1) = 9 * z + 1 := by
  let a := 3 ^ (j + 6) * t
  have ha : 27 * a = 512 * z + 1 := by
    rw [← hz]
    dsimp only [a]
    rw [show j + 9 = (j + 6) + 3 by omega, pow_add]
    ring
  let q := 19 * z - a
  have hrep : a = 19 + 512 * q := by dsimp only [q]; omega
  have hq : z = 1 + 27 * q := by omega
  have hLstart : 2 ^ (j + 12) * t - 6 = 10 + 2 ^ 4 * (2 ^ (j + 8) * t - 1) := by
    have hp : 0 < 2 ^ (j + 8) * t := by positivity
    rw [show j + 12 = (j + 8) + 4 by omega, pow_add,
      show 2 ^ (j + 8) * 2 ^ 4 * t = 16 * (2 ^ (j + 8) * t) by ring]
    norm_num
    omega
  have hL4 : shortcutStep^[4] (2 ^ (j + 12) * t - 6) = 2 ^ (j + 8) * (3 * t) - 1 := by
    rw [hLstart, shortcutIterate_add_pow,
      show shortcutStep^[4] 10 = 2 by decide, show shortcutSlope 4 10 = 3 by decide,
      show 2 ^ (j + 8) * (3 * t) = 3 * (2 ^ (j + 8) * t) by ring]
    have hp : 0 < 2 ^ (j + 8) * t := by positivity
    omega
  have hleft : shortcutStep^[j + 12] (2 ^ (j + 12) * t - 6) = 0 + 2 ^ 9 * z := by
    rw [show j + 12 = (j + 8) + 4 by omega, iterate_add_apply, hL4,
      pairedReturn_allOdd (j + 8) (3 * t) (by positivity),
      show 3 ^ (j + 8) * (3 * t) = 3 ^ (j + 9) * t by
        rw [show j + 9 = (j + 8) + 1 by omega, pow_succ 3 (j + 8)]; ring, hz]
    norm_num
  have hRstart : 9 * (2 ^ (j + 12) * t - 6) + 1 =
      4043 + 2 ^ 12 * (2 ^ j * (9 * t) - 1) := by
    have hp : 0 < 2 ^ j * t := by positivity
    rw [pow_add, show 2 ^ j * 2 ^ 12 * t = 4096 * (2 ^ j * t) by ring,
      show 2 ^ j * (9 * t) = 9 * (2 ^ j * t) by ring]
    norm_num
    omega
  have hR12 : shortcutStep^[12] (9 * (2 ^ (j + 12) * t - 6) + 1) = 2 ^ j * (729 * t) - 1 := by
    rw [hRstart, shortcutIterate_add_pow,
      show shortcutStep^[12] 4043 = 80 by decide, show shortcutSlope 12 4043 = 81 by decide,
      show 2 ^ j * (9 * t) = 9 * (2 ^ j * t) by ring,
      show 2 ^ j * (729 * t) = 729 * (2 ^ j * t) by ring]
    have hp : 0 < 2 ^ j * t := by positivity
    omega
  have hright : shortcutStep^[j + 12] (9 * (2 ^ (j + 12) * t - 6) + 1) = 18 + 2 ^ 9 * q := by
    rw [iterate_add_apply, hR12, pairedReturn_allOdd j (729 * t) (by positivity),
      show 3 ^ j * (729 * t) = a by dsimp only [a]; rw [pow_add]; ring, hrep]
    norm_num
  constructor
  · rw [show j + 21 = 9 + (j + 12) by omega, iterate_add_apply, hleft,
      shortcutIterate_add_pow, show shortcutStep^[9] 0 = 0 by decide,
      show shortcutSlope 9 0 = 1 by decide]
    simp
  · rw [show j + 21 = 9 + (j + 12) by omega, iterate_add_apply, hright,
      shortcutIterate_add_pow, show shortcutStep^[9] 18 = 10 by decide,
      show shortcutSlope 9 18 = 243 by decide, hq]
    ring

/-- Either nonzero ternary cofactor phase at valuation at least `21`
can be moved to a smaller admissible comparison at the same endpoints. -/
theorem gapTwo_pairedReturn_center_iff_of_smaller {j t z : ℕ} (hj : 12 ≤ j) (ht : 0 < t)
    (hz : 3 ^ (j + 9) * t = 512 * z + 1) (htmod : t % 3 ≠ 0)
    (hsmall : ∀ v < z, v % 3 = 1 → (HasBoundedOrbit v ↔ HasBoundedOrbit (9 * v + 1))) :
    HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 1) := by
  have hpow : 2 ^ (j + 12) * t = 16 * (2 ^ (j + 8) * t) := by
    rw [show j + 12 = (j + 8) + 4 by omega, pow_add]
    ring
  have hNZ : (2 ^ (j + 8) * t) % 3 ≠ 0 := by
    intro h
    have hp : Nat.Prime 3 := by decide
    rcases hp.dvd_mul.mp (Nat.dvd_iff_mod_eq_zero.mpr h) with h₂ | hₜ
    · exact (by decide : ¬ 3 ∣ (2 : ℕ)) (hp.dvd_of_dvd_pow h₂)
    · exact htmod (Nat.dvd_iff_mod_eq_zero.mp hₜ)
  by_cases hphase : (2 ^ (j + 8) * t) % 3 = 2
  · have h := gapTwo_pairedReturn_iff_of_smaller (j := j + 5) (t := t) (z := z)
    exact h (by omega) ht (by simpa [Nat.add_assoc] using hz)
      (by simpa [Nat.add_assoc] using hphase) hsmall
  have hvphase : (2 ^ (j + 12) * t - 6) % 3 = 1 := by
    have hp : 0 < 2 ^ (j + 8) * t := by positivity
    rw [hpow]
    omega
  have hmajor : (2 : ℕ) ^ (j + 21) < 3 ^ (j + 9) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [show 12 + k + 21 = 33 + k by omega, show 12 + k + 9 = 21 + k by omega,
      pow_add, pow_add]
    exact (Nat.mul_lt_mul_of_pos_right (by decide : (2 : ℕ) ^ 33 < 3 ^ 21)
      (by positivity : 0 < (2 : ℕ) ^ k)).trans_le
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 3) k))
  have hbound := Nat.mul_lt_mul_of_pos_right hmajor ht
  rw [hz, show 2 ^ (j + 21) * t = 512 * (2 ^ (j + 12) * t) by
    rw [show j + 21 = (j + 12) + 9 by omega, pow_add]; ring] at hbound
  have hvlt : 2 ^ (j + 12) * t - 6 < z := by omega
  obtain ⟨hL, hR⟩ := gapTwo_pairedReturn_complementEndpoints ht hz
  have hL' := hasBoundedOrbit_iff_of_commonShortcutEndpoint (u := 0)
    (by simpa only [iterate_zero, id_eq] using hL)
  have hR' := hasBoundedOrbit_iff_of_commonShortcutEndpoint (u := 0)
    (by simpa only [iterate_zero, id_eq] using hR)
  exact hL'.symm.trans ((hsmall _ hvlt hvphase).trans hR')

private theorem pairedReturn_extract_three {n : ℕ} (hn : 0 < n) :
    ∃ k t : ℕ, 0 < t ∧ t % 3 ≠ 0 ∧ n = 3 ^ k * t := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hm : n % 3 = 0
    · obtain ⟨k, t, ht, htmod, he⟩ := ih (n / 3) (by omega) (by omega)
      refine ⟨k + 1, t, ht, htmod, ?_⟩
      calc
        n = 3 * (n / 3) := by omega
        _ = 3 ^ (k + 1) * t := by rw [he, pow_succ]; ring
    · exact ⟨0, n, hn, hm, by simp⟩

/-- An entire ternary neighborhood is excluded at a least normalized
even-base mismatch. -/
theorem gapTwo_pairedReturn_center_of_dvd_iff_of_smaller {z : ℕ}
    (hd : 3 ^ 21 ∣ 512 * z + 1)
    (hsmall : ∀ v < z, v % 3 = 1 → (HasBoundedOrbit v ↔ HasBoundedOrbit (9 * v + 1))) :
    HasBoundedOrbit z ↔ HasBoundedOrbit (9 * z + 1) := by
  obtain ⟨r, hr⟩ := hd
  have hrpos : 0 < r := by
    by_contra h
    have hz : r = 0 := by omega
    rw [hz, mul_zero] at hr
    omega
  obtain ⟨k, t, ht, htmod, he⟩ := pairedReturn_extract_three hrpos
  apply gapTwo_pairedReturn_center_iff_of_smaller (j := 12 + k) (t := t) (by omega) ht _ htmod hsmall
  calc
    3 ^ (12 + k + 9) * t = 3 ^ 21 * (3 ^ k * t) := by
      rw [show 12 + k + 9 = 21 + k by omega, pow_add, Nat.mul_assoc]
    _ = 512 * z + 1 := by rw [← he, ← hr]

#print axioms gapTwo_pairedReturn_endpoints
#print axioms gapTwo_pairedReturn_hasSmaller
#print axioms gapTwo_pairedReturn_iff_of_smaller
#print axioms gapTwo_pairedReturn_complementEndpoints
#print axioms gapTwo_pairedReturn_center_iff_of_smaller
#print axioms gapTwo_pairedReturn_center_of_dvd_iff_of_smaller

end CollatzConjecture
