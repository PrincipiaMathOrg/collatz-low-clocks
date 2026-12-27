import Mathlib
import Collatz.Community.Ledger.LeastEscaperRecord

/-!
# Two-sided record inequality and the orbit-minimum prefix

`T = shortcutStep`, `J = oddCount t x`.
* `lower`: `3^J · x ≤ 2^t · T^t x` (with `LeastEscaperRecord.upper`, a two-sided bound).
* `min_prefix`: if `a ≤ T^s a` for all `s` (e.g. `a` the minimum of a cycle, or a least escaper),
  then `2^t < 2·3^J` whenever `3^J ≤ a`.
* `cycle_lt`: on a positive cycle `T^p a = a`, `0 < p`: `3^J < 2^p`; and
  `cycle_size`: `2·a·(2^p - 3^J) + 2^p ≤ 3^J · 2^p`.
-/

namespace CollatzConjecture.OrbitMinRecord

open Function CollatzConjecture.SignedPrefixGate

theorem lower : ∀ (t x : ℕ), 3 ^ (oddCount t x) * x ≤ 2 ^ t * shortcutStep^[t] x
  | 0, x => by simp [oddCount]
  | t + 1, x => by
    have ih := lower t (shortcutStep x)
    rw [iterate_succ_apply, CylinderBlockMoments.oc_succ, pow_succ 2 t, pow_add]
    generalize shortcutStep^[t] (shortcutStep x) = Z at ih ⊢
    generalize 3 ^ (oddCount t (shortcutStep x)) = G at ih ⊢
    generalize 2 ^ t = A at ih ⊢
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [TenHalvingMerger.step_of_even h] at ih
      rw [h, pow_zero, mul_one]
      have hx : x = 2 * (x / 2) := by omega
      rw [hx]
      generalize x / 2 = y at ih ⊢
      linarith
    · rw [TenHalvingMerger.step_of_odd h] at ih
      have e : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      rw [h, pow_one]
      generalize (3 * x + 1) / 2 = q at ih e
      have h' : G * (2 * q) = G * (3 * x + 1) := by rw [e]
      linarith

/-- Any start that never goes below itself has odd share `≥ log₃ 2` (up to one step) while
`3^J ≤ a`. -/
theorem min_prefix {a : ℕ} (hge : ∀ s, a ≤ shortcutStep^[s] a) (t : ℕ)
    (hJ : 3 ^ (oddCount t a) ≤ a) : 2 ^ t < 2 * 3 ^ (oddCount t a) := by
  have U := LeastEscaperRecord.upper t a
  have hg := hge t
  have hA1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  generalize shortcutStep^[t] a = Z at U hg
  generalize 3 ^ (oddCount t a) = G at U hJ ⊢
  generalize 2 ^ t = A at U hA1 ⊢
  have h1 : 2 * A * a ≤ 2 * A * Z := Nat.mul_le_mul_left (2 * A) hg
  have h2 : G * A ≤ a * A := Nat.mul_le_mul_right A hJ
  have h3 : A * a < 2 * G * a := by nlinarith
  exact Nat.lt_of_mul_lt_mul_right h3

theorem cycle_lt {a p : ℕ} (ha : 0 < a) (hp : 0 < p) (hc : shortcutStep^[p] a = a) :
    3 ^ (oddCount p a) < 2 ^ p := by
  have L := lower p a
  rw [hc] at L
  have hle : 3 ^ (oddCount p a) ≤ 2 ^ p := Nat.le_of_mul_le_mul_right L ha
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    have h3 : (3 ^ (oddCount p a)) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    have h2 : (2 ^ p) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hp.ne')
    omega

theorem cycle_size {a p : ℕ} (hc : shortcutStep^[p] a = a) :
    2 * a * (2 ^ p - 3 ^ (oddCount p a)) + 2 ^ p ≤ 3 ^ (oddCount p a) * 2 ^ p := by
  have U := LeastEscaperRecord.upper p a
  rw [hc] at U
  have hG : 1 ≤ 3 ^ (oddCount p a) := Nat.one_le_pow _ _ (by norm_num)
  generalize 3 ^ (oddCount p a) = G at U hG ⊢
  generalize 2 ^ p = A at U ⊢
  rcases le_or_gt G A with h | h
  · obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left]
    nlinarith
  · have : A - G = 0 := by omega
    rw [this, mul_zero, zero_add]
    nlinarith

end CollatzConjecture.OrbitMinRecord
