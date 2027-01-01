import Mathlib.Tactic

-- 729-trit negative screen, sixth staged slice
-- (lean-49a064f77e0f; TritScreen729Core,
-- TritScreenDepthCore, TritScreenResidueCore,
-- TritScreenCertificateCore, TritScreenRegistrationCore
-- landed).
-- Distinct exact V residue/count arithmetic and pole
-- contact interfaces with hypotheses explicit.
-- NOT established: signed certificate over 729 lifts to
-- depth 23, contact at 24, tariff/cofinal registrations.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.TritScreenPoleCore

/-- Exact residues of V = 114241740 at moduli not used in
    earlier slices. -/
theorem V_pole_residues :
    114241740 % 7 = 4 ∧ 114241740 % 11 = 8 ∧
    114241740 % 13 = 2 ∧ 114241740 % 17 = 6 ∧
    114241740 % 19 = 3 ∧ 114241740 % 23 = 4 ∧
    114241740 % 31 = 13 ∧ 114241740 % 128 = 76 ∧
    114241740 % 256 = 204 ∧ 114241740 % 2048 = 204 := by
  norm_num

theorem V_division :
    114241740 = 4 * 28560435 ∧ 114241740 < 3 ^ 17 := by
  norm_num

/-- Depth/count arithmetic: 3^23 and 3^24 exact values and
    the 729-lift refinement count 729 * 81 = 59049 = 3^10
    (counts only; no certificate is checked here). -/
theorem depth_counts :
    3 ^ 23 = 94143178827 ∧ 3 ^ 24 = 282429536481 ∧
    729 * 81 = 59049 ∧ 59049 = 3 ^ 10 := by
  norm_num

/-- Ternary tree node count through depth 23 (exact count
    only). -/
theorem ternary_tree_size_23 :
    (∑ i ∈ Finset.range 24, 3 ^ i) = 141214768240 := by
  norm_num [Finset.sum_range_succ]

/-- Pole-contact interface: no contact at any depth ≤ 23
    plus contact at 24 makes 24 the first contact depth, as
    a form with both inputs explicit. -/
theorem first_contact_24_form {contact : ℕ → Prop}
    (hneg : ∀ d, d ≤ 23 → ¬ contact d)
    (h24 : contact 24) :
    contact 24 ∧ ∀ d, contact d → 24 ≤ d := by
  refine ⟨h24, fun d hd => by
    by_contra hlt
    exact hneg d (by omega) hd⟩

/-- Lift-coverage interface: every lift screened to depth
    23 plus contact at 24 for every lift, as a conjunction
    form with both inputs explicit. -/
theorem screen_and_contact_form {Lift : Type*}
    {screened contact24 : Lift → Prop}
    (hscreen : ∀ l, screened l)
    (hcontact : ∀ l, contact24 l) :
    ∀ l, screened l ∧ contact24 l :=
  fun l => ⟨hscreen l, hcontact l⟩

/-- Tariff strictness interface: a strict tariff bound
    transported through an explicit comparison stays strict
    against the larger budget. Form only. -/
theorem tariff_strict_form {cost tariff budget : ℕ}
    (hstrict : cost < tariff) (hle : tariff ≤ budget) :
    cost < budget :=
  lt_of_lt_of_le hstrict hle

end CollatzConjecture.TritScreenPoleCore
