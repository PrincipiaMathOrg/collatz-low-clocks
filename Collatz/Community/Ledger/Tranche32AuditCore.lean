import Collatz.Community.Ledger.Tranche59AuditCore

namespace Tranche32Audit

/-- Exact audit of the tranche-32 band figures (n-7d83434254):
mod-36 missing counts sum to the stated 8325, complement over
`L = 1492992` is 1484667, exact density `1484667 / 1492992`
= 0.9944239486882716, NOT the stated 0.9916359230324074, which
equals `1 - (3 * 8325 / 2) / 1492992` (missing count scaled by
3/2, same pattern as tranches 43, 45, 47, 48, 49, 51, 55, 58,
59). The 104-template cover and per-template validity remain
unproved; per the critic steer this is a census row, not a
chain to an open step. -/
theorem counts_sum :
    2494 + 2277 + 1651 + 1392 + 279 + 232 = 8325 := by norm_num

theorem complement : 1492992 - 8325 = 1484667 := by norm_num

theorem density_exact :
    (99 : ℚ) / 100 < 1484667 / 1492992 ∧
    (1484667 : ℚ) / 1492992 < 1 ∧
    (1 : ℚ) - 8325 / 1492992 = 1484667 / 1492992 := by
  norm_num

theorem stated_density_scaled :
    (1 : ℚ) - (3 * 8325 / 2) / 1492992 < 1484667 / 1492992 := by
  norm_num

theorem template_map_injective :
    Function.Injective (fun y : ℕ => 1 + 729 * y) := by
  intro a b h
  simp only at h
  omega

theorem package
    {P : ℕ → Prop}
    (hP : ∀ r : ℕ, r < 1492992 → P r ∨ r < 8325) :
    (∀ r : ℕ, r < 1492992 → P r ∨ r < 8325) ∧
    1492992 - 8325 = 1484667 :=
  ⟨hP, complement⟩

end Tranche32Audit
