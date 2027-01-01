import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Ray-40 signed-tail pair classification: arithmetic core.
   Part lean-c1ba9c41d8d0.  The 31-label table, rational
   shortcut orbits, cycle residues and no-other-crossings
   enumeration identification are explicit hypotheses; this
   file proves the stated crossing-list arithmetic: indices
   in range, least clock 65, cycle-length parameters. -/

namespace Ray40SignedTailCore

/-- Exact centre parameters. -/
theorem params : 3 ^ 22 = 31381059609 ∧
    40125677255 % 2 = 1 ∧ 31 = 16 + 15 := by decide

/-- The four stated first crossings, as (clock, lower, upper). -/
def crossings : List (Nat × Nat × Nat) :=
  [(65, 16, 5), (104, 5, 7), (137, 6, 7), (138, 12, 13)]

/-- Every crossing index lies in the 31-endpoint menu. -/
theorem indices_in_range :
    ∀ c ∈ crossings, c.2.1 < 31 ∧ c.2.2 < 31 := by decide

/-- Every crossing clock is at least 65, and 65 occurs:
    least fixed high-tail clock is 65. -/
theorem least_clock :
    (∀ c ∈ crossings, 65 ≤ c.1) ∧ (65, 16, 5) ∈ crossings := by
  decide

/-- Crossing clocks are strictly increasing in list order. -/
theorem clocks_increasing : 65 < 104 ∧ 104 < 137 ∧ 137 < 138 := by
  decide

/-- Signed-coordinate cycle lengths 1, 3, 11 all divide 33,
    and entry by step 200 leaves at least 167 steps of cycle. -/
theorem cycle_params : 33 % 1 = 0 ∧ 33 % 3 = 0 ∧ 33 % 11 = 0 ∧
    200 - 33 = 167 := by decide

/-- Meeting criterion transport: if intercepts and exponents
    agree for a pair, they agree with roles swapped. -/
theorem meet_symm {zi zj ei ej : Nat}
    (hz : zi = zj) (he : ei = ej) : zj = zi ∧ ej = ei :=
  ⟨hz.symm, he.symm⟩

/-- Assembly with table, orbit, residue and enumeration
    identification explicit. -/
theorem package
    (table orbits residues enumeration : Prop)
    (ht : table) (ho : orbits) (hr : residues) (he : enumeration) :
    table ∧ orbits ∧ residues ∧ enumeration ∧
      (∀ c ∈ crossings, 65 ≤ c.1) :=
  ⟨ht, ho, hr, he, least_clock.1⟩

end Ray40SignedTailCore
