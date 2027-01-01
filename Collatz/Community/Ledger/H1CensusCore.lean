import Mathlib.Tactic

-- All-H1 single-donor equivalence, second staged slice
-- (lean-4d5dfd8a4312; first slice H1SingleDonorCore landed
-- check fee02630a6cc414789067dadade2abdb).
-- Exact census arithmetic from the part statement and
-- abstract branch-and-bound / exclusion transfer forms.
-- NOT established: 1,194-row census check, all-integer
-- branch-and-bound, three singleton exclusions, second-donor
-- one-donor certificate, finite-chain equivalence.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.H1CensusCore

theorem census_arithmetic :
    1194 = 2 * 597 ∧ 1194 = 3 * 398 ∧ 4 - 3 = 1 := by
  norm_num

/-- Exclusion form: four candidates with three excluded
    leave at most the remaining class, as a counting form. -/
theorem exclusion_count {excluded remaining : ℕ}
    (h : excluded + remaining = 4) (he : excluded = 3) :
    remaining = 1 := by omega

/-- Branch-and-bound form: a bound verified on every branch
    gives the bound at each named branch. -/
theorem branch_bound_form {Branch : Type*}
    (bound : Branch → Prop) (h : ∀ b, bound b) (b : Branch) :
    bound b := h b

/-- Chain-length form: equivalence at every finite length
    gives equivalence at each named length. -/
theorem chain_length_form (equiv : ℕ → Prop)
    (h : ∀ n, equiv n) (n : ℕ) : equiv n := h n

/-- One-donor certificate form: a complete certificate for
    the remaining class gives the class conclusion. -/
theorem one_donor_form {Cls : Type*}
    (certified conclusion : Cls → Prop)
    (h : ∀ c, certified c → conclusion c) {c : Cls}
    (hc : certified c) : conclusion c := h c hc

end CollatzConjecture.H1CensusCore
