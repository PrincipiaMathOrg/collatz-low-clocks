import Mathlib.Tactic

-- Original-wallet H19/H20 classification, seventh staged slice
-- (lean-933b0679ad65; six prior WalletH19H20 slices landed).
-- Distinct donor-acceptance interfaces with hypotheses
-- explicit, plus exact count arithmetic.
-- NOT established: 5,056-cylinder H19 certificate, 15,414
-- H20 enumeration, all-parameter incidence, iff exports.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.WalletH19H20DonorCore

theorem donor_count_residues :
    5056 % 13 = 12 ∧ 15414 % 13 = 9 ∧
    5056 % 17 = 7 ∧ 15414 % 17 = 12 ∧
    5056 % 19 = 2 ∧ 15414 % 19 = 5 ∧
    5056 % 23 = 19 ∧ 15414 % 23 = 4 := by
  norm_num

theorem donor_arithmetic :
    5056 + 15414 = 20470 ∧ 15414 = 3 * 5138 ∧
    5056 < 15414 := by
  norm_num

/-- Donor acceptance trichotomy form: H≤19 direct, H20 direct,
    or H20 comparator exhaust acceptance, as a form. -/
theorem donor_trichotomy_form {accept direct comparator : Prop}
    (hiff : accept ↔ direct ∨ comparator)
    (hacc : accept) :
    direct ∨ comparator :=
  hiff.mp hacc

/-- No-comparator form: H20 acceptance with no comparator
    forces direct, given the iff export. -/
theorem donor_no_comparator_form {accept direct comparator : Prop}
    (hiff : accept ↔ direct ∨ comparator)
    (hacc : accept) (hnc : ¬ comparator) :
    direct := by
  rcases hiff.mp hacc with h | h
  · exact h
  · exact absurd h hnc

/-- Price-barrier contrapositive form: failure of the barrier
    bound at H=20 with positive B gives a strict excess. -/
theorem barrier_excess_form {B x : ℚ}
    (h : ¬ (9 * 3 ^ 20 : ℚ) * B ≤ 2 ^ 78 * x) :
    2 ^ 78 * x < (9 * 3 ^ 20 : ℚ) * B :=
  not_le.mp h

/-- Finite-component form: components indexed below a bound
    from an explicit uniform hypothesis. -/
theorem finite_component_form {P : ℕ → Prop} {bound : ℕ}
    (h : ∀ i, i < bound → P i) {i : ℕ} (hi : i < bound) :
    P i :=
  h i hi

end CollatzConjecture.WalletH19H20DonorCore
