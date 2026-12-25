import Mathlib

namespace CollatzConjecture.TauPhiDynamics

/- Exact rational tau = a/b and Phi = tau + 1/b dynamics
for the H/D/O/A/I/J moves on (a,b), from note
n-3db5480492.  Each move's (a', b') relation is stated
explicitly; b ≠ 0 is the only hypothesis needed for the
identities.  No R1/V/alpha-bound claim.  mu0.51 is
paper+finite, not Lean-established here. -/

/-- tau coordinate. -/
def tau (a b : ℚ) : ℚ := a / b

/-- Phi coordinate. -/
def Phi (a b : ℚ) : ℚ := tau a b + 1 / b

/-- H: (a/2, b/2).  tau delta 0, Phi delta +1/b. -/
theorem move_H {a b : ℚ} (hb : b ≠ 0) :
    tau (a / 2) (b / 2) = tau a b ∧
    Phi (a / 2) (b / 2) = Phi a b + 1 / b := by
  simp only [Phi, tau]
  constructor <;> field_simp <;> ring

/-- D: (2a, 2b).  tau delta 0, Phi delta -1/(2b). -/
theorem move_D {a b : ℚ} (hb : b ≠ 0) :
    tau (2 * a) (2 * b) = tau a b ∧
    Phi (2 * a) (2 * b) = Phi a b - 1 / (2 * b) := by
  simp only [Phi, tau]
  constructor <;> field_simp <;> ring

/-- O: ((3a+1)/2, 3b/2).  tau delta +1/(3b), Phi delta 0. -/
theorem move_O {a b : ℚ} (hb : b ≠ 0) :
    tau ((3 * a + 1) / 2) (3 * b / 2) = tau a b + 1 / (3 * b) ∧
    Phi ((3 * a + 1) / 2) (3 * b / 2) = Phi a b := by
  simp only [Phi, tau]
  constructor <;> field_simp <;> ring

/-- A: (4a+1, 4b).  tau delta +1/(4b), Phi delta -1/(2b). -/
theorem move_A {a b : ℚ} (hb : b ≠ 0) :
    tau (4 * a + 1) (4 * b) = tau a b + 1 / (4 * b) ∧
    Phi (4 * a + 1) (4 * b) = Phi a b - 1 / (2 * b) := by
  simp only [Phi, tau]
  constructor <;> field_simp <;> ring

/-- I: ((2a-1)/3, 2b/3).  tau delta -1/(2b), Phi delta 0. -/
theorem move_I {a b : ℚ} (hb : b ≠ 0) :
    tau ((2 * a - 1) / 3) (2 * b / 3) = tau a b - 1 / (2 * b) ∧
    Phi ((2 * a - 1) / 3) (2 * b / 3) = Phi a b := by
  simp only [Phi, tau]
  constructor <;> field_simp <;> ring

/-- J: ((a-1)/4, b/4).  tau delta -1/b, Phi delta +2/b. -/
theorem move_J {a b : ℚ} (hb : b ≠ 0) :
    tau ((a - 1) / 4) (b / 4) = tau a b - 1 / b ∧
    Phi ((a - 1) / 4) (b / 4) = Phi a b + 2 / b := by
  simp only [Phi, tau]
  constructor <;> field_simp <;> ring

/-- alpha identity: if b = 2^(imin+s) * 3^n then
tau * 2^imin * 3^n = a / 2^s. -/
theorem alpha_eq (a : ℚ) (imin s n : ℕ) :
    tau a (2 ^ (imin + s) * 3 ^ n) * 2 ^ imin * 3 ^ n =
      a / 2 ^ s := by
  simp only [tau]
  rw [pow_add]
  field_simp

end CollatzConjecture.TauPhiDynamics
