import Mathlib.Tactic

-- 729-trit negative screen, third staged slice
-- (lean-49a064f77e0f; TritScreen729Core and
-- TritScreenDepthCore already landed).
-- Distinct exact V-residue / lift-power arithmetic and the
-- first-hit interface with hypotheses explicit.
-- NOT established: signed first-hit/registration certificate
-- over all 729 lifts to depth 23, WalletPoleOpenings contact
-- at 24, strict tariff, cofinal registrations.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.TritScreenResidueCore

theorem V_residues :
    114241740 % 4 = 0 ∧ 114241740 % 8 = 4 ∧
    114241740 % 9 = 6 ∧ 114241740 % 27 = 15 ∧
    114241740 % 729 = 150 := by
  norm_num

theorem V_band :
    114241740 < 3 ^ 17 ∧ 3 ^ 17 - 114241740 = 14898423 ∧
    114241740 = 3 * 38080580 := by
  norm_num

theorem lift_powers :
    3 ^ 6 = 729 ∧ 3 ^ 7 = 2187 ∧ 3 ^ 23 = 94143178827 ∧
    3 ^ 24 = 3 * 3 ^ 23 := by
  norm_num

/-- First-hit interface: no hit through depth 23 and a hit
    at depth 24 give first hit exactly at 24, as a form with
    the screen/contact facts as explicit hypotheses. -/
theorem first_hit_24 {hit : ℕ → Prop}
    (hno : ∀ d, d ≤ 23 → ¬ hit d) (h24 : hit 24) :
    hit 24 ∧ ∀ d, d < 24 → ¬ hit d := by
  refine ⟨h24, fun d hd => hno d (by omega)⟩

/-- Lift-count interface: 729 lifts each splitting into
    three children give 2187 children, counting form only. -/
theorem lift_children {children : ℕ}
    (h : children = 729 * 3) : children = 2187 := by
  omega

end CollatzConjecture.TritScreenResidueCore
