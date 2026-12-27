import Mathlib

namespace CdeaDeltaZeroGap

/-- Block `A^a`: letter `A x = (x - 2) / 2`, applied `a` times.
Closed form with `X = (1/2)^a`. -/
def blockA (a : ℕ) (x : ℚ) : ℚ := (1 / 2 : ℚ) ^ a * x - 2 * (1 - (1 / 2 : ℚ) ^ a)

/-- Block `C^s`: letter `C x = (x + c) / 2`, applied `s` times. -/
def blockC (c : ℚ) (s : ℕ) (x : ℚ) : ℚ :=
  (1 / 2 : ℚ) ^ s * x + c * (1 - (1 / 2 : ℚ) ^ s)

/-- Block `D^d`: letter `D x = (3x + c) / 2`, applied `d` times. -/
def blockD (c : ℚ) (d : ℕ) (x : ℚ) : ℚ :=
  (3 / 2 : ℚ) ^ d * x + c * ((3 / 2 : ℚ) ^ d - 1)

/-- Block `E^s`: letter `E x = (3x - 2) / 2`, applied `s` times. -/
def blockE (s : ℕ) (x : ℚ) : ℚ :=
  (3 / 2 : ℚ) ^ s * x - 2 * ((3 / 2 : ℚ) ^ s - 1)

/-- `CDEA(s)` at `δ = 0`: counts `C = s, D = d, E = s, A = a`,
letters acting left to right from `0`. -/
def runCDEA (c : ℚ) (s a d : ℕ) : ℚ :=
  blockA a (blockE s (blockD c d (blockC c s 0)))

/-- `DEAC(s)` at `δ = 0`, same counts, left to right from `0`. -/
def runDEAC (c : ℚ) (s a d : ℕ) : ℚ :=
  blockC c s (blockA a (blockE s (blockD c d 0)))

/-- `ACDE(s)` at `δ = 0`, same counts, left to right from `0`. -/
def runACDE (c : ℚ) (s a d : ℕ) : ℚ :=
  blockE s (blockD c d (blockC c s (blockA a 0)))

/-- DEAC gap closed form:
`run(DEAC(s)) - run(CDEA(s)) = (1-Y) X [(c+2)(2^a+V) - 2cUV - 4]`
with `X = 2^-a, Y = 2^-s, U = (3/2)^d, V = (3/2)^s`. -/
theorem gap_deac (c : ℚ) (s a d : ℕ) :
    runDEAC c s a d - runCDEA c s a d =
      (1 - (1 / 2 : ℚ) ^ s) * (1 / 2 : ℚ) ^ a *
        ((c + 2) * ((2 : ℚ) ^ a + (3 / 2 : ℚ) ^ s)
          - 2 * c * (3 / 2 : ℚ) ^ d * (3 / 2 : ℚ) ^ s - 4) := by
  have hX : (1 / 2 : ℚ) ^ a * (2 : ℚ) ^ a = 1 := by
    rw [← mul_pow]
    norm_num
  unfold runDEAC runCDEA blockA blockC blockD blockE
  linear_combination
    (-((1 - (1 / 2 : ℚ) ^ s) * (c + 2))) * hX

/-- ACDE gap closed form:
`run(ACDE(s)) - run(CDEA(s)) = (1-X) [V (U (2c - (c+2)Y) - (c+2)) + 4]`. -/
theorem gap_acde (c : ℚ) (s a d : ℕ) :
    runACDE c s a d - runCDEA c s a d =
      (1 - (1 / 2 : ℚ) ^ a) *
        ((3 / 2 : ℚ) ^ s *
            ((3 / 2 : ℚ) ^ d * (2 * c - (c + 2) * (1 / 2 : ℚ) ^ s) - (c + 2))
          + 4) := by
  unfold runACDE runCDEA blockA blockC blockD blockE
  ring

#print axioms gap_deac
#print axioms gap_acde

end CdeaDeltaZeroGap
