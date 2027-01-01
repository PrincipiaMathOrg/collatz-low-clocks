import Collatz.Community.Ledger.Tranche49AuditCore

namespace Tranche51Audit

/-- Exact audit of the tranche-51 band figures (n-9af0d41161):
mod-36 missing counts sum to the stated 19968, complement over
`L = 5971968` is 5952000, exact density `5952000 / 5971968`
= 0.996656378600823, NOT the stated 0.9949845679012346, which
equals `1 - (3 * 19968 / 2) / 5971968` (missing count scaled by
3/2, same pattern as tranches 43, 45, 47, 48, 49, 58). The
186-template cover and per-template validity remain unproved;
per the critic steer this is a census row, not a chain to an
open step. -/
theorem counts_sum :
    2782 + 4516 + 6141 + 728 + 5054 + 747 = 19968 := by norm_num

theorem complement : 5971968 - 19968 = 5952000 := by norm_num

theorem density_exact :
    (99 : ℚ) / 100 < 5952000 / 5971968 ∧
    (5952000 : ℚ) / 5971968 < 1 ∧
    (1 : ℚ) - 19968 / 5971968 = 5952000 / 5971968 := by
  norm_num

theorem stated_density_scaled :
    (1 : ℚ) - (3 * 19968 / 2) / 5971968 < 5952000 / 5971968 := by
  norm_num

theorem template_map_injective :
    Function.Injective (fun y : ℕ => 1 + 729 * y) := by
  intro a b h
  simp only at h
  omega

theorem package
    {P : ℕ → Prop}
    (hP : ∀ r : ℕ, r < 5971968 → P r ∨ r < 19968) :
    (∀ r : ℕ, r < 5971968 → P r ∨ r < 19968) ∧
    5971968 - 19968 = 5952000 :=
  ⟨hP, complement⟩

end Tranche51Audit
