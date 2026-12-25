import Collatz.Community.Ledger.Tranche32AuditCore

namespace Tranche65Audit

/-- Exact audit of the tranche-65 figures (n-33bfcf8596):
mod-36 missing counts sum to the stated 16880, complement over
`L = 5971968` is 5955088, exact density `5955088 / 5971968`,
NOT the stated density, which equals
`1 - (3 * 16880 / 2) / 5971968` (missing count scaled by 3/2,
same pattern as earlier tranches). The 210-template cover
and per-template validity remain unproved; per the critic steer
this is a census row, not a chain to an open step. -/
theorem counts_sum :
    2411 + 3300 + 5405 + 728 + 4352 + 684 = 16880 := by norm_num

theorem complement : 5971968 - 16880 = 5955088 := by norm_num

theorem density_exact :
    (99 : ℚ) / 100 < 5955088 / 5971968 ∧
    (5955088 : ℚ) / 5971968 < 1 ∧
    (1 : ℚ) - 16880 / 5971968 = 5955088 / 5971968 := by
  norm_num

theorem stated_density_scaled :
    (1 : ℚ) - (3 * 16880 / 2) / 5971968 < 5955088 / 5971968 := by
  norm_num

theorem template_map_injective :
    Function.Injective (fun y : ℕ => 1 + 729 * y) := by
  intro a b h
  simp only at h
  omega

theorem package
    {P : ℕ → Prop}
    (hP : ∀ r : ℕ, r < 5971968 → P r ∨ r < 16880) :
    (∀ r : ℕ, r < 5971968 → P r ∨ r < 16880) ∧
    5971968 - 16880 = 5955088 :=
  ⟨hP, complement⟩

end Tranche65Audit
