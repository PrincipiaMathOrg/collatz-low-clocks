import Collatz.Community.Ledger.FirstPurchaseWindowCore

namespace FirstPurchaseScaleCore

/-- Second staged slice, first purchase population
(lean-90213faf7c88): scale arithmetic. With
`K = 3r + 172`, clock window endpoints are
`4r + 397 < τ ≤ 147r + 6095`; extension
`s = 5698 + 144r` exceeds `144r`. Concrete obstruction,
paid extension, physical clocks and tail unproved;
neither open step discharged, Collatz not proved. -/
theorem window_endpoints {r t : Nat}
    (h1 : 3 * r + 172 + 225 + r < t)
    (h2 : t ≤ 3 * r + 172 + 5923 + 144 * r) :
    4 * r + 397 < t ∧ t ≤ 147 * r + 6095 := by omega

theorem extension_gt (r : Nat) : 144 * r < 5698 + 144 * r := by omega

theorem package {r t : Nat}
    (h1 : 3 * r + 172 + 225 + r < t)
    (h2 : t ≤ 3 * r + 172 + 5923 + 144 * r) :
    4 * r + 397 < t ∧ 144 * r < 5698 + 144 * r :=
  ⟨(window_endpoints h1 h2).1, extension_gt r⟩

end FirstPurchaseScaleCore
