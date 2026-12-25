/- Post-exit merger counts: count arithmetic core.
   Part lean-39bed1fa5dc4.  Census enumeration and transport are
   explicit hypotheses; this file proves the stated depth-30
   count arithmetic: covered 47770779 of 2^29 (new 1420293),
   subgroup covered 3249576 of 2^27 (new 253518), both shares
   below 1/10 and 1/40 respectively, cleared of denominators. -/

namespace PostExitMergerCountsCore

theorem covered_lt_total : 47770779 < 2 ^ 29 := by decide

theorem subgroup_lt_total : 3249576 < 2 ^ 27 := by decide

theorem share_lt_tenth : 47770779 * 10 < 2 ^ 29 := by decide

theorem subgroup_share_lt : 3249576 * 40 < 2 ^ 27 := by decide

theorem new_le_covered : 1420293 ≤ 47770779 ∧ 253518 ≤ 3249576 := by
  decide

/-- Assembly with census/transport identification explicit. -/
theorem package
    (census transport : Prop)
    (hc : census) (ht : transport) :
    census ∧ transport ∧ 47770779 < 2 ^ 29 ∧ 3249576 < 2 ^ 27 := by
  exact ⟨hc, ht, covered_lt_total, subgroup_lt_total⟩

end PostExitMergerCountsCore
