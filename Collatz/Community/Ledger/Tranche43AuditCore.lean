import Collatz.Community.Ledger.GuardedB15MaskCore

namespace Tranche43Audit

/-- Exact audit of the tranche-43 band figures (n-19400502be):
the mod-36 missing-lift counts sum to the stated 24800, the
complement over `L = 5971968` is 5947168, and the exact cover
density is `5947168 / 5971968`, which is NOT the stated
0.9937708976337448: that decimal equals `1 - 37200 / 5971968`,
i.e. it uses a missing count of 37200 = 3 * 24800 / 2. The
146-template cover, per-template validity on residue classes,
and the state-file contents remain unproved; per the critic
steer this is a census row, not a link to an open step. -/
theorem counts_sum :
    3708 + 5100 + 7659 + 800 + 6696 + 837 = 24800 := by norm_num

theorem complement : 5971968 - 24800 = 5947168 := by norm_num

theorem density_exact :
    (5947168 : ℚ) / 5971968 = 185849 / 186624 ∧
    (99 : ℚ) / 100 < 5947168 / 5971968 ∧
    (5947168 : ℚ) / 5971968 < 1 := by
  norm_num

/-- The stated density 0.9937708976337448 corresponds to a
missing count of 37200 over the same L, exactly 3/2 times the
stated missing count 24800. -/
theorem stated_density_missing_count :
    37200 = 3 * 24800 / 2 ∧
    (1 : ℚ) - 37200 / 5971968 < 5947168 / 5971968 := by
  norm_num

theorem missing_fraction_exact :
    (24800 : ℚ) / 5971968 = 775 / 186624 ∧
    (1 : ℚ) - 24800 / 5971968 = 5947168 / 5971968 := by
  norm_num

/-- Template map `y ↦ 1 + 729 * y` is injective. -/
theorem template_map_injective :
    Function.Injective (fun y : ℕ => 1 + 729 * y) := by
  intro a b h
  simp only at h
  omega

/-- Conditional package: under the explicit unproved hypothesis
that the 146-template cover misses exactly the stated residue
classes, the covered count is 5947168 of 5971968. -/
theorem package
    {P : ℕ → Prop}
    (hP : ∀ r : ℕ, r < 5971968 → P r ∨ r < 24800) :
    (∀ r : ℕ, r < 5971968 → P r ∨ r < 24800) ∧
    5971968 - 24800 = 5947168 :=
  ⟨hP, complement⟩

end Tranche43Audit
