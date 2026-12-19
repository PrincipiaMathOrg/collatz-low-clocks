import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.PhysicalPeriodicSize

open Function

/-- Record the affine offset and bound it as a function of the number of odd steps. -/
private theorem iterate_offset (d x : ℕ) :
    ∃ a q : ℕ, 2^d * (shortcutStep^[d]) x = 3^a*x+q ∧
      2^a*(q+2^d) ≤ 2^d*3^a := by
  induction d with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ d ih =>
    obtain ⟨a, q, hEq, hOffset⟩ := ih
    let y := (shortcutStep^[d]) x
    have hNext : (shortcutStep^[d+1]) x = shortcutStep y := iterate_succ_apply' _ _ _
    by_cases he : Even y
    · have hStep : 2*shortcutStep y = y := by
        simp only [shortcutStep, ite_eq_left he]
        rw [Nat.even_iff] at he
        omega
      refine ⟨a, q, ?_, ?_⟩
      · rw [hNext, pow_succ, Nat.mul_assoc, hStep]
        exact hEq
      · rw [pow_succ]
        calc
          _ ≤ 2^a*(2*(q+2^d)) := Nat.mul_le_mul_left _ (by omega)
          _ = 2*(2^a*(q+2^d)) := by ring
          _ ≤ 2*(2^d*3^a) := Nat.mul_le_mul_left _ hOffset
          _ = _ := by ring
    · have hStep : 2*shortcutStep y = 3*y+1 := by
        simp only [shortcutStep, ite_eq_right he]
        rw [Nat.even_iff] at he
        omega
      refine ⟨a+1, 3*q+2^d, ?_, ?_⟩
      · rw [hNext, pow_succ, Nat.mul_assoc, hStep, pow_succ]
        calc
          _ = 3*(2^d*y)+2^d := by ring
          _ = _ := by rw [show 2^d*y = 3^a*x+q from hEq]; ring
      · calc
          _ = 6*(2^a*(q+2^d)) := by simp only [pow_succ]; ring
          _ ≤ 6*(2^d*3^a) := Nat.mul_le_mul_left _ hOffset
          _ = _ := by simp only [pow_succ]; ring

/-- Every positive shortcut-periodic point has square at most eight to its period.
The given period may be any positive period, including a multiple of the least one. -/
theorem square_le_eight_pow {z d : ℕ} (hz : 0 < z) (hd : 0 < d)
    (hperiod : (shortcutStep^[d]) z = z) : z^2 ≤ 8^d := by
  obtain ⟨a, q, hEq, hOffset⟩ := iterate_offset d z
  rw [hperiod] at hEq
  have hSlope : (3 : ℕ)^a ≤ 2^d :=
    Nat.le_of_mul_le_mul_right (by omega) hz
  have hOdd : Odd ((3 : ℕ)^a) := (by decide : Odd (3 : ℕ)).pow
  have hEven : Even ((2 : ℕ)^d) :=
    (even_iff_two_dvd).mpr (dvd_pow_self 2 (ne_of_gt hd))
  have hStrict : (3 : ℕ)^a < 2^d :=
    lt_of_le_of_ne hSlope (fun h => (Nat.not_even_iff_odd.mpr hOdd) (h.symm ▸ hEven))
  have hzq : z ≤ q := by
    have hmul := Nat.mul_le_mul_right z (Nat.succ_le_of_lt hStrict)
    rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul, hEq] at hmul
    omega
  have hq : 2^a*q ≤ 2^d*3^a :=
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans hOffset
  have hQSquare : q^2 ≤ 4^d*3^a := by
    have sq_pow (b n : ℕ) : (b^n)^2 = (b^2)^n := by
      rw [← pow_mul, Nat.mul_comm n 2, pow_mul]
    have hMul : 4^a*q^2 ≤ 4^a*(4^d*3^a) := calc
      _ = (2^a*q)^2 := by rw [mul_pow, sq_pow]; rfl
      _ ≤ (2^d*3^a)^2 := Nat.pow_le_pow_left hq 2
      _ = 4^d*9^a := by rw [mul_pow, sq_pow 2, sq_pow 3]; rfl
      _ ≤ 4^d*12^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 4^a*(4^d*3^a) := by rw [show (12 : ℕ) = 4*3 by decide, mul_pow]; ring
    exact Nat.le_of_mul_le_mul_left hMul (by positivity)
  calc
    z^2 ≤ q^2 := Nat.pow_le_pow_left hzq 2
    _ ≤ 4^d*3^a := hQSquare
    _ ≤ 4^d*2^d := Nat.mul_le_mul_left _ hSlope
    _ = 8^d := by rw [← mul_pow]; rfl

#print axioms square_le_eight_pow

end CollatzConjecture.PhysicalPeriodicSize
