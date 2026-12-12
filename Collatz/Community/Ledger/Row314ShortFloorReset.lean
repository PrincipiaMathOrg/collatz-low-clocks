import Collatz.Community.Ledger.ThreeHeightSixGateCertificates

namespace CollatzConjecture.Row314ShortFloorReset

open ThreeHeightSixGateCertificates (Form endpoint)
open private endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

private theorem floor_endpoint :
    endpoint ⟨295316637947, 549755813888⟩ 29 = ⟨7892904754, 14693280768⟩ := by
  decide +kernel

private theorem synchronized_endpoint :
    endpoint ⟨60768456165627, 562949953421312⟩ 29 = ⟨1624153789234, 15045919506432⟩ := by
  decide +kernel

/-- The 39-bit marker sends every lift to the positive Floor ticket in 29 steps. -/
theorem floor_reset (v : ℕ) :
    shortcutStep^[29] (295316637947 + 549755813888*v) = 7892904754 + 14693280768*v := by
  have run := endpoint_value (⟨295316637947, 549755813888⟩ : Form) 29 v (by decide +kernel)
  rw [floor_endpoint] at run
  exact run

/-- The 49-bit marker reaches the synchronized Floor subprogression in 29 steps. -/
theorem synchronized_reset (v : ℕ) :
    shortcutStep^[29] (60768456165627 + 562949953421312*v) =
      1624153789234 + 15045919506432*v := by
  have run := endpoint_value (⟨60768456165627, 562949953421312⟩ : Form) 29 v (by decide +kernel)
  rw [synchronized_endpoint] at run
  exact run

#print axioms floor_reset
#print axioms synchronized_reset
end CollatzConjecture.Row314ShortFloorReset
