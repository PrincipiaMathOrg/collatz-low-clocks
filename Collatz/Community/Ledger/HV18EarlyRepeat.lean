import Collatz.Community.Ledger.HV18RepeatedFactor

namespace CollatzConjecture.HV18EarlyRepeat
open RestrictedMinima RestrictedMinima.Letter RestrictedMinimaRunBounds

theorem prefix_cube {P : List Letter} {w b : ℕ} (hp : Path P w b) (hw : 0 < w) :
    b^3 ≤ 2^(2 * binaryCost P) * w^3 := by
  induction hp with
  | nil => simp [binaryCost]
  | @cons l P w v b hs hp ih =>
    have hwv : 0 < v := hw.trans_le (path_le (Path.cons hs (Path.nil v)))
    have hstep : 2*v ≤ 3*w := by
      cases l <;> simp only [StepOK] at hs <;> omega
    have hc := Nat.pow_le_pow_left hstep 3
    have hv : v^3 ≤ 4*w^3 := by
      simp only [mul_pow] at hc
      norm_num at hc
      omega
    have hb : 2 ≤ 2 * bcost l := by cases l <;> decide
    calc
      b^3 ≤ 2^(2*binaryCost P)*v^3 := ih hwv
      _ ≤ 2^(2*binaryCost P)*(4*w^3) := Nat.mul_le_mul_left _ hv
      _ = 2^(2*binaryCost P+2)*w^3 := by rw [pow_add]; ring
      _ ≤ 2^(2*binaryCost (l::P))*w^3 := by
        apply Nat.mul_le_mul_right
        apply Nat.pow_le_pow_right (by decide)
        simp only [binaryCost]
        omega

/-- The two occurrences may overlap. The bound uses the position of the later
start and the binary cost of the common factor. -/
theorem cubic_of_two_starts {P S : List Letter} {w a b x y c : ℕ}
    (hw : 0 < w) (hab : a < b) (ha : 0 < a)
    (prePath : Path P w b) (left : Path S a x) (right : Path S b y)
    (budget : c + 2 * binaryCost P ≤ 3 * binaryCost S) : 2^c < w^3 := by
  have hm := (HV18Rectangle.path_modEq left right).1
  have hsep := Nat.le_of_dvd (by omega : 0 < b-a) ((Nat.modEq_iff_dvd' hab.le).mp hm)
  have hlt : 2^binaryCost S < b := by omega
  have hpow := Nat.pow_lt_pow_left hlt (by decide : 3 ≠ 0)
  have h : 2^(2*binaryCost P) * 2^c < 2^(2*binaryCost P) * w^3 := by
    calc
      _ = 2^(c+2*binaryCost P) := by rw [pow_add]; ring
      _ ≤ 2^(3*binaryCost S) := Nat.pow_le_pow_right (by decide) budget
      _ = (2^binaryCost S)^3 := by rw [←pow_mul]; congr 1; omega
      _ < b^3 := hpow
      _ ≤ _ := prefix_cube prePath hw
  exact Nat.lt_of_mul_lt_mul_left h

end CollatzConjecture.HV18EarlyRepeat
