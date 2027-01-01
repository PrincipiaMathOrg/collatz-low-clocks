import Collatz.Community.Ledger.FirstPurchaseScaleCore

namespace FirstPurchaseCountCore

/-- Third staged slice, first purchase population
(lean-90213faf7c88): clock-window counting arithmetic.
With `K = 3r + 172`, clocks satisfy
`4r + 397 < t ≤ 147r + 6095`, a window containing exactly
`143r + 5698` integers; the extension size
`s = 5698 + 144r` exceeds the window width by `r`, and
`K + 225 + r = 4r + 397`. Concrete obstruction, paid
extension, physical clocks and tail unproved; neither
open step discharged, Collatz not proved. -/
theorem window_card (r : Nat) :
    (147 * r + 6095) - (4 * r + 397) = 143 * r + 5698 := by
  omega

theorem extension_sub_width (r : Nat) :
    (5698 + 144 * r) - (143 * r + 5698) = r := by
  omega

theorem lower_endpoint (r : Nat) :
    3 * r + 172 + 225 + r = 4 * r + 397 := by
  omega

theorem package {r t : Nat}
    (h1 : 3 * r + 172 + 225 + r < t)
    (h2 : t ≤ 3 * r + 172 + 5923 + 144 * r) :
    4 * r + 397 < t ∧ t ≤ 147 * r + 6095 ∧
      (147 * r + 6095) - (4 * r + 397) = 143 * r + 5698 :=
  ⟨(FirstPurchaseScaleCore.window_endpoints h1 h2).1,
   (FirstPurchaseScaleCore.window_endpoints h1 h2).2,
   window_card r⟩

end FirstPurchaseCountCore
