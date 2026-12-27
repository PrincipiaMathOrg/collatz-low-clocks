import Mathlib.Tactic

-- Original-wallet H19/H20, fourth staged slice
-- (lean-933b0679ad65; WalletH19H20Core,
-- WalletH19H20BarrierCore, WalletH19H20PartitionCore landed).
-- Distinct exact count residues and incidence/iff interfaces.
-- NOT established: certificates, enumeration, incidence,
-- iff exports. Collatz not proved;
-- noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.WalletH19H20IncidenceCore

theorem count_residues :
    5056 % 576 = 448 ∧ 15414 % 576 = 438 ∧
    5056 % 729 = 682 ∧ 15414 % 729 = 105 := by
  norm_num

theorem count_gcds :
    Nat.gcd 5056 314 = 2 ∧ Nat.gcd 15414 314 = 2 ∧
    5056 = 16 * 316 ∧ 15414 = 2 * 7707 := by
  norm_num

/-- Incidence counting interface: if every cylinder is
    incident to a component and each component is incident
    to at most k cylinders, the cylinder count is at most
    k times the component count. Both inputs explicit. -/
theorem incidence_count_bound {cyl comp k : ℕ}
    (hcover : cyl ≤ k * comp) (hk : 0 < k) :
    cyl / k ≤ comp := by
  exact Nat.div_le_of_le_mul hcover

/-- Iff-export interface: H19 and H20 acceptance exports
    jointly give acceptance equivalence at both heights,
    as a form only. -/
theorem iff_exports_form
    {accept19 direct accept20 comparator : Prop}
    (h19 : accept19 ↔ direct)
    (h20 : accept20 ↔ direct ∨ comparator) :
    (accept19 → direct) ∧ (direct → accept20) ∧
      (comparator → accept20) :=
  ⟨h19.mp, fun hd => h20.mpr (Or.inl hd),
    fun hc => h20.mpr (Or.inr hc)⟩

/-- Unique-pair incidence interface: a unique reciprocal
    pair incident to a component determines that component
    for any other incident pair, form only. -/
theorem unique_incidence {α β : Type*}
    (incident : α → β → Prop)
    (huniq : ∀ a b c, incident a c → incident b c → a = b)
    {a b : α} {c : β}
    (ha : incident a c) (hb : incident b c) : a = b :=
  huniq a b c ha hb

theorem barrier_ratio :
    31381059609 = 3 * 10460353203 ∧
    10460353203 % 3 = 0 ∧ 31381059609 % 9 = 0 := by
  norm_num

end CollatzConjecture.WalletH19H20IncidenceCore
