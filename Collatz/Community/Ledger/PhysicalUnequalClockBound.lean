import Collatz.Ledger.OddMergerObstruction

namespace CollatzConjecture.PhysicalUnequalClockBound

open Function

private theorem clock_eq_of_mul_eq {i j a b : ℕ} (ha : Odd a) (hb : Odd b)
    (h : 2 ^ j * a = 2 ^ i * b) : i = j := by
  have exclude {k l s t : ℕ} (lt : k < l) (odd : Odd t)
      (eq : 2 ^ l * s = 2 ^ k * t) : False := by
    have left : (2 : ℕ) ^ l * s = 2 ^ k * (2 ^ (l - k) * s) := by
      rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le lt.le]
    have cancel := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) (left.symm.trans eq)
    have evenPow : Even ((2 : ℕ) ^ (l - k)) :=
      (even_iff_two_dvd).mpr (dvd_pow_self 2 (by omega))
    exact (Nat.not_even_iff_odd.mpr odd) (cancel ▸ evenPow.mul_right s)
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (exclude lt hb h).elim
  · exact eq
  · exact (exclude gt ha h.symm).elim

/-- If the physical arms of an odd multiple meet at distinct clocks at most
`H`, their parent is at most `3^H`. -/
theorem le_three_pow_of_meeting {B m i j H : ℕ} (hB : 0 < B) (hm : Odd m)
    (hi : i ≤ H) (hj : j ≤ H) (hne : i ≠ j)
    (meet : shortcutStep^[i] B = shortcutStep^[j] (m * B - 1)) :
    B ≤ 3 ^ H := by
  let U := m * B - 1
  let a := shortcutSlope i B
  let b := shortcutSlope j U
  let A := 2 ^ (H - i) * a
  let D := 2 ^ (H - j) * (b * m)
  have hU : U + 1 = m * B := by
    have : 0 < m * B := Nat.mul_pos (by have := Nat.odd_iff.mp hm; omega) hB
    exact Nat.sub_add_cancel this
  have hDistinct : A ≠ D := by
    exact fun h => hne (by
      have oddSlope (k x : ℕ) : Odd (shortcutSlope k x) := by
        rw [shortcutSlope_eq_three_pow]
        exact (show Odd (3 : ℕ) by decide).pow
      have clocks := clock_eq_of_mul_eq (oddSlope i B) ((oddSlope j U).mul hm) h
      omega)
  have cross : A * B ≤ D * B + 3 ^ H ∧ D * B ≤ A * B + 3 ^ H := by
    have lift (k x : ℕ) (hk : k ≤ H) :
        (2 ^ (H - k) * shortcutSlope k x) * (x + 1) ≤ 2 ^ H * (shortcutStep^[k] x + 1) ∧
        2 ^ H * (shortcutStep^[k] x + 1) ≤
          (2 ^ (H - k) * shortcutSlope k x) * x + 3 ^ H := by
      obtain ⟨lower, upper⟩ := shortcutIterate_add_one_bounds k x
      have den : (2 : ℕ) ^ (H - k) * 2 ^ k = 2 ^ H := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      have err : (2 : ℕ) ^ (H - k) * 3 ^ k ≤ 3 ^ H := calc
        _ ≤ 3 ^ (H - k) * 3 ^ k :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
        _ = _ := by rw [← pow_add, Nat.sub_add_cancel hk]
      constructor
      · calc
          _ = 2 ^ (H - k) * (shortcutSlope k x * (x + 1)) := by rw [Nat.mul_assoc]
          _ ≤ 2 ^ (H - k) * (2 ^ k * (shortcutStep^[k] x + 1)) :=
            Nat.mul_le_mul_left _ lower
          _ = _ := by rw [← Nat.mul_assoc, den]
      · calc
          _ = 2 ^ (H - k) * (2 ^ k * (shortcutStep^[k] x + 1)) := by
            rw [← Nat.mul_assoc, den]
          _ ≤ 2 ^ (H - k) * (shortcutSlope k x * x + 3 ^ k) := Nat.mul_le_mul_left _ upper
          _ = (2 ^ (H - k) * shortcutSlope k x) * x + 2 ^ (H - k) * 3 ^ k := by ring
          _ ≤ _ := Nat.add_le_add_left err _
    obtain ⟨leftLow, leftHigh⟩ := lift i B hi
    obtain ⟨rightLow, rightHigh⟩ := lift j U hj
    have hu : U ≤ m * B := by omega
    have rightHigh' := rightHigh.trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left (2 ^ (H - j) * b) hu) (3 ^ H))
    have leftLow' := (Nat.mul_le_mul_left A (Nat.le_succ B)).trans leftLow
    rw [hU, ← meet] at rightLow
    rw [← meet] at rightHigh'
    exact ⟨leftLow'.trans (by simpa only [D, Nat.mul_assoc] using rightHigh'),
      (show D * B ≤ 2 ^ H * (shortcutStep^[i] B + 1) by
        simpa only [D, b, Nat.mul_assoc] using rightLow).trans leftHigh⟩
  rcases lt_or_gt_of_ne hDistinct with h | h
  · exact (show B ≤ 3 ^ H by
      have mulBound := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h)
      rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at mulBound
      omega)
  · exact (show B ≤ 3 ^ H by
      have mulBound := Nat.mul_le_mul_right B (Nat.succ_le_of_lt h)
      rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul] at mulBound
      omega)

#print axioms le_three_pow_of_meeting

end CollatzConjecture.PhysicalUnequalClockBound
