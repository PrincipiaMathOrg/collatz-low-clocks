import Mathlib

/- Shield wavelet obstruction, staged exact-constant core
(part lean-c89d22e225c7).

With `q = 3 / 4` and phase exponents `d = (1, 2, 3, 0, 1, 0)`,
the envelope `E = q ^ d` takes values
`(3/4, 9/16, 27/64, 1, 3/4, 1)`, so `max E = 1` and every value
is positive. The four inverse root classes mod 162 at phase 11,
`111, 33, 59, 83`, are pairwise distinct. The stated constants
satisfy `17125245 / 16777216 > 1`, `287 / 384 < 1`, and
`492 / 481 > 1` exactly. Interface: a norm-one `F` with
`TF(11) >= 17125245 / 16777216 > 1` rules out any fixed-block
sup contraction factor `<= 1` at that phase.

NOT established here: the operator `T` on unit residues, the
spaces `X_k`, existence of the norm-one `F` in every `X_k`
(`k >= 5`), the restricted sup-norm limit, `P2 T^r E` identity,
or any transfer to noDivergentOrbit or noNontrivialCycle.
Collatz is not proved. -/

namespace CollatzConjecture.ShieldWaveletCore

/-- Envelope values `E = (3/4)^d`, `d = (1,2,3,0,1,0)`. -/
theorem envelope_values :
    ((3 / 4 : ℝ) ^ 1, (3 / 4 : ℝ) ^ 2, (3 / 4 : ℝ) ^ 3,
      (3 / 4 : ℝ) ^ 0, (3 / 4 : ℝ) ^ 1, (3 / 4 : ℝ) ^ 0)
    = (3 / 4, 9 / 16, 27 / 64, 1, 3 / 4, 1) := by
  norm_num

/-- Every envelope value is in `(0, 1]`. -/
theorem envelope_le_one (d : ℕ) : (0 : ℝ) < (3 / 4) ^ d
    ∧ (3 / 4 : ℝ) ^ d ≤ 1 := by
  constructor
  · positivity
  · exact pow_le_one₀ (by norm_num) (by norm_num)

/-- Inverse root classes mod 162 are pairwise distinct. -/
theorem root_classes_distinct :
    (111 : ZMod 162) ≠ 33 ∧ (111 : ZMod 162) ≠ 59
    ∧ (111 : ZMod 162) ≠ 83 ∧ (33 : ZMod 162) ≠ 59
    ∧ (33 : ZMod 162) ≠ 83 ∧ (59 : ZMod 162) ≠ 83 := by
  decide

/-- Phase-11 lower bound exceeds one exactly. -/
theorem phase11_gt_one : (1 : ℝ) < 17125245 / 16777216 := by
  norm_num

/-- Projection factor is below one exactly. -/
theorem proj_factor_lt_one : (287 : ℝ) / 384 < 1 := by
  norm_num

/-- Phase-5 value exceeds one exactly. -/
theorem phase5_gt_one : (1 : ℝ) < 492 / 481 := by
  norm_num

/-- No sup contraction interface: if `TF11 >= 17125245/16777216`
then no factor `c <= 1` bounds `TF11` for a norm-one input. -/
theorem no_sup_contraction {TF11 c : ℝ}
    (hTF : 17125245 / 16777216 ≤ TF11) (hc : c ≤ 1) :
    ¬ TF11 ≤ c := by
  intro h
  have h1 := phase11_gt_one
  linarith

end CollatzConjecture.ShieldWaveletCore
