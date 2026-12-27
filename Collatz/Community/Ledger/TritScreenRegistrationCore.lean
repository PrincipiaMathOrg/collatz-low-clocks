import Mathlib.Tactic

-- 729-trit negative screen, fifth staged slice
-- (lean-49a064f77e0f; TritScreen729Core,
-- TritScreenDepthCore, TritScreenResidueCore,
-- TritScreenCertificateCore landed).
-- Distinct exact V residues and registration interfaces.
-- NOT established: signed first-hit/registration certificate
-- over all 729 lifts to depth 23, WalletPoleOpenings contact
-- at 24, strict tariff, cofinal registrations.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.TritScreenRegistrationCore

theorem V_small_residues :
    114241740 % 7 = 4 ∧ 114241740 % 11 = 8 ∧
    114241740 % 13 = 2 ∧ 114241740 % 17 = 6 ∧
    114241740 % 31 = 13 := by
  norm_num

/-- Ternary tree node count through depth 24 (exact count
    only; this does not evaluate the signed screen). -/
theorem ternary_tree_size_24 :
    (∑ i ∈ Finset.range 25, 3 ^ i) = 423644304721 := by
  norm_num [Finset.sum_range_succ]

/-- Cofinal registration interface: registrations at
    arbitrarily large depths give a registration beyond any
    named bound, as a form with cofinality explicit. -/
theorem cofinal_registration {registered : ℕ → Prop}
    (hcofinal : ∀ bound, ∃ d, bound ≤ d ∧ registered d)
    (bound : ℕ) :
    ∃ d, bound ≤ d ∧ registered d :=
  hcofinal bound

/-- Registration-before-contact interface: every lift
    registered by depth 23 and contacting at 24 gives the
    joint statement per lift, form only. -/
theorem registered_then_contact {Lift : Type*}
    {registered : Lift → Prop} {contact : Lift → ℕ}
    (hreg : ∀ l, registered l)
    (hcontact : ∀ l, contact l = 24) (l : Lift) :
    registered l ∧ contact l = 24 :=
  ⟨hreg l, hcontact l⟩

/-- Strict-tariff interface: a strict tariff bound at
    depth 24 is preserved under any larger budget, form
    only. -/
theorem tariff_budget_mono {cost budget budget' : ℕ}
    (hcost : cost < budget) (hbudget : budget ≤ budget') :
    cost < budget' :=
  lt_of_lt_of_le hcost hbudget

end CollatzConjecture.TritScreenRegistrationCore
