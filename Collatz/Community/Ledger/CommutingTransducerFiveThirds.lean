import Mathlib

namespace CommutingTransducerFiveThirds

def fa (t : ℚ) : ℚ := (8 * t - 5) / 9
def fb (t : ℚ) : ℚ := (8 * t - 7) / 9
def f11 (z : ℚ) : ℚ := (4 * z - 5) / 9
def f21 (z : ℚ) : ℚ := (8 * z - 7) / 9
def f31 (z : ℚ) : ℚ := (16 * z - 11) / 9
def G0 (x : ℚ) : ℚ := (5 * x + 14) / 3
def G1 (x : ℚ) : ℚ := (10 * x + 29) / 3

theorem G0_fa (t : ℚ) : G0 (fa t) = f11 (G1 t) := by
  simp only [G0, fa, f11, G1]; ring

theorem G0_fb (t : ℚ) : G0 (fb t) = f21 (G0 t) := by
  simp only [G0, fb, f21]; ring

theorem G1_fa (t : ℚ) : G1 (fa t) = f21 (G1 t) := by
  simp only [G1, fa, f21]; ring

theorem G1_fb (t : ℚ) : G1 (fb t) = f31 (G0 t) := by
  simp only [G1, fb, f31, G0]; ring

/-- The slope factor `5/3` can never turn a slope `2^a / 3^d`-type
quantity into another `2^b / 3^c`: cleared of denominators, `5` would
have to divide a product of powers of `2` and `3`. -/
theorem five_mul_pow_ne (a b c d : ℕ) :
    (5 : ℚ) * 2 ^ a * 3 ^ d ≠ 2 ^ b * 3 ^ c := by
  intro h
  have hnat : 5 * 2 ^ a * 3 ^ d = 2 ^ b * 3 ^ c := by
    exact_mod_cast h
  have hdvd : 5 ∣ 2 ^ b * 3 ^ c := ⟨2 ^ a * 3 ^ d, by rw [← hnat]; ring⟩
  have hp : Nat.Prime 5 := by norm_num
  rcases (hp.dvd_mul.mp hdvd) with h2 | h3
  · rcases (hp.dvd_of_dvd_pow h2) with h2'
    norm_num at h2'
  · rcases (hp.dvd_of_dvd_pow h3) with h3'
    norm_num at h3'

/-- Signed version, for the swap `R(x) = -x - 12`: negating does not
help, since the left side is negative and the right side positive. -/
theorem neg_five_mul_pow_ne (a b c d : ℕ) :
    -((5 : ℚ) * 2 ^ a * 3 ^ d) ≠ 2 ^ b * 3 ^ c := by
  intro h
  have hpos : (0 : ℚ) < 2 ^ b * 3 ^ c := by positivity
  have hneg : -((5 : ℚ) * 2 ^ a * 3 ^ d) < 0 := by
    have : (0 : ℚ) < 5 * 2 ^ a * 3 ^ d := by positivity
    linarith
  rw [h] at hneg
  exact absurd hneg (not_lt.mpr hpos.le)

end CommutingTransducerFiveThirds
