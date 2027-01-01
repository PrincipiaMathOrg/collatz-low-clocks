import Mathlib

/-! [lean-c] Stage 9 draft for lean-18a4a177c455: beta block
iterates and closed forms.  Steps from the delegate goal:
C: v |-> (v+c)/2, D: v |-> (3v+c)/2, E: v |-> (3v-2)/2,
A: v |-> (v-2)/2.  Partner-diff identification is later stage. -/

namespace CollatzConjecture.ThrDBetaBlocks

noncomputable def betaC : ℕ → ℝ → ℝ → ℝ
  | 0, _, v => v
  | n + 1, c, v => (betaC n c v + c) / 2

noncomputable def betaD : ℕ → ℝ → ℝ → ℝ
  | 0, _, v => v
  | n + 1, c, v => (3 * betaD n c v + c) / 2

noncomputable def betaE : ℕ → ℝ → ℝ
  | 0, v => v
  | n + 1, v => (3 * betaE n v - 2) / 2

noncomputable def betaA : ℕ → ℝ → ℝ
  | 0, v => v
  | n + 1, v => (betaA n v - 2) / 2

theorem betaC_closed (n : ℕ) (c v : ℝ) :
    betaC n c v = (1 / 2 : ℝ) ^ n * v + c * (1 - (1 / 2 : ℝ) ^ n) := by
  induction n with
  | zero => simp [betaC]
  | succ n ih =>
    rw [show betaC (n + 1) c v = (betaC n c v + c) / 2 from rfl, ih, pow_succ]
    ring

theorem betaD_closed (n : ℕ) (c v : ℝ) :
    betaD n c v = (3 / 2 : ℝ) ^ n * (v + c) - c := by
  induction n with
  | zero => simp [betaD]
  | succ n ih =>
    rw [show betaD (n + 1) c v = (3 * betaD n c v + c) / 2 from rfl, ih, pow_succ]
    ring

theorem betaE_closed (n : ℕ) (v : ℝ) :
    betaE n v = 2 + (3 / 2 : ℝ) ^ n * (v - 2) := by
  induction n with
  | zero => simp [betaE]
  | succ n ih =>
    rw [show betaE (n + 1) v = (3 * betaE n v - 2) / 2 from rfl, ih, pow_succ]
    ring

theorem betaA_closed (n : ℕ) (v : ℝ) :
    betaA n v = -2 + (1 / 2 : ℝ) ^ n * (v + 2) := by
  induction n with
  | zero => simp [betaA]
  | succ n ih =>
    rw [show betaA (n + 1) v = (betaA n v - 2) / 2 from rfl, ih, pow_succ]
    ring

/-- CDEA block value from v0 = 0, in closed form. -/
theorem betaCDEA_closed (g d e a : ℕ) (c : ℝ) :
    betaA a (betaE e (betaD d c (betaC g c 0)))
      = -2 + (1 / 2 : ℝ) ^ a
          * (2 + (3 / 2 : ℝ) ^ e
              * ((3 / 2 : ℝ) ^ d * (c * (1 - (1 / 2 : ℝ) ^ g) + c) - c - 2)
            + 2) := by
  rw [betaA_closed, betaE_closed, betaD_closed, betaC_closed]
  ring

end CollatzConjecture.ThrDBetaBlocks
