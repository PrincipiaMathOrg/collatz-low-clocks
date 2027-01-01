import Mathlib.Tactic

-- Original-wallet H19/H20 classification, fifth staged slice
-- (lean-933b0679ad65; WalletH19H20Core,
-- WalletH19H20BarrierCore, WalletH19H20PartitionCore,
-- WalletH19H20IncidenceCore landed).
-- Distinct exact count arithmetic and iff-export interfaces
-- with hypotheses explicit.
-- NOT established: 5,056-cylinder H19 certificate, 15,414
-- H20 enumeration, all-parameter incidence, iff exports.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.WalletH19H20ExportCore

/-- Exact cylinder-count arithmetic (counts only; no
    enumeration is performed here). -/
theorem cylinder_count_arithmetic :
    5056 + 15414 = 20470 ∧ 15414 - 5056 = 10358 ∧
    5056 * 3 = 15168 ∧ 15414 = 2 * 7707 := by
  norm_num

theorem count_export_residues :
    5056 % 7 = 2 ∧ 5056 % 11 = 7 ∧ 5056 % 128 = 64 ∧
    15414 % 7 = 0 ∧ 15414 % 11 = 3 ∧ 15414 % 64 = 54 ∧
    314 % 7 = 6 ∧ 314 % 64 = 58 := by
  norm_num

/-- Barrier coefficient values at H = 19 and H = 20. -/
theorem barrier_coefficients :
    9 * 3 ^ 19 = 10460353203 ∧
    9 * 3 ^ 20 = 31381059609 ∧
    9 * 3 ^ 20 = 3 * (9 * 3 ^ 19) := by
  norm_num

/-- H≤19 export interface: acceptance iff direct, as a form
    with the iff explicit. -/
theorem h19_export_form {accept direct : Prop}
    (hiff : accept ↔ direct) :
    accept ↔ direct :=
  hiff

/-- H20 export interface: acceptance iff direct or the
    unique comparator, as a form with the iff explicit. -/
theorem h20_export_form {accept direct comparator : Prop}
    (hiff : accept ↔ direct ∨ comparator) :
    accept ↔ direct ∨ comparator :=
  hiff

/-- Combined export: H19 acceptance implies H20 acceptance
    when both iff exports hold, as a form. -/
theorem export_mono_form {accept19 direct accept20 comparator : Prop}
    (h19 : accept19 ↔ direct)
    (h20 : accept20 ↔ direct ∨ comparator)
    (hacc : accept19) :
    accept20 :=
  h20.mpr (Or.inl (h19.mp hacc))

/-- Collision interface: two parameters with equal affine
    price and nonzero slope are equal, as a form. -/
theorem collision_form {slope a b c : ℚ}
    (hslope : slope ≠ 0)
    (h : slope * a + c = slope * b + c) :
    a = b := by
  have : slope * a = slope * b := by linarith
  exact mul_left_cancel₀ hslope this

end CollatzConjecture.WalletH19H20ExportCore
