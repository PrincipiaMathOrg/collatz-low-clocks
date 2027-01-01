import Mathlib
import Collatz.Community.Ledger.BandJ2Stage8

/-! Stage11 draft lean-282e40ac071f DO NOT SUBMIT until stage10 verdict:
alpha/t parametrization bridge. With j=2, alpha = (3/2)^(m+2) * (1/2)^a
and t = (2/3)^(m+2), so alpha * t = (1/2)^a exactly, and the stage8
concrete-t sign criteria restate directly in alpha. Concrete CDEA
predicate identification NOT in this file. -/
namespace BandJ2Stage11

open BandJ2Stage1 BandJ2Stage8

theorem alpha_mul_t (m a : ℕ) :
    ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * (2 / 3) ^ (m + 2)
      = (1 / 2) ^ a := by
  have h : (3 / 2 : ℝ) ^ (m + 2) * (2 / 3) ^ (m + 2) = 1 := by
    rw [← mul_pow]; norm_num
  calc ((3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a) * (2 / 3) ^ (m + 2)
      = ((3 / 2 : ℝ) ^ (m + 2) * (2 / 3) ^ (m + 2)) * (1 / 2) ^ a := by ring
    _ = (1 / 2) ^ a := by rw [h, one_mul]

theorem alpha_pos (m a : ℕ) :
    0 < (3 / 2 : ℝ) ^ (m + 2) * (1 / 2) ^ a := by positivity

end BandJ2Stage11
