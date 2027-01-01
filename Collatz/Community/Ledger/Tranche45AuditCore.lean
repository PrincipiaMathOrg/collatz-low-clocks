import Collatz.Community.Ledger.GuardedB15MaskCore

namespace Tranche45Audit

/-- Exact audit of the tranche-45 band figures (n-e3f71dba60):
mod-36 missing counts sum to the stated 23413, complement over
`L = 5971968` is 5948555, exact density `5948555 / 5971968`
= 0.996079516835991, NOT the stated 0.9941192752539866, which
equals `1 - (3 * 23413 / 2) / 5971968` (missing count scaled by
3/2, same pattern as tranches 43 and 58). The 156-template
cover and per-template validity remain unproved; per the critic
steer this is a census row, not a chain to an open step. -/
theorem counts_sum :
    3327 + 4840 + 7314 + 800 + 6304 + 828 = 23413 := by norm_num

theorem complement : 5971968 - 23413 = 5948555 := by norm_num

theorem density_exact :
    (99 : ℚ) / 100 < 5948555 / 5971968 ∧
    (5948555 : ℚ) / 5971968 < 1 ∧
    (1 : ℚ) - 23413 / 5971968 = 5948555 / 5971968 := by
  norm_num

/-- Stated density uses missing count scaled by 3/2:
`1 - (3 * 23413 / 2) / 5971968 < 5948555 / 5971968`. -/
theorem stated_density_scaled :
    (1 : ℚ) - (3 * 23413 / 2) / 5971968 < 5948555 / 5971968 := by
  norm_num

theorem template_map_injective :
    Function.Injective (fun y : ℕ => 1 + 729 * y) := by
  intro a b h
  simp only at h
  omega

theorem package
    {P : ℕ → Prop}
    (hP : ∀ r : ℕ, r < 5971968 → P r ∨ r < 23413) :
    (∀ r : ℕ, r < 5971968 → P r ∨ r < 23413) ∧
    5971968 - 23413 = 5948555 :=
  ⟨hP, complement⟩

end Tranche45Audit
