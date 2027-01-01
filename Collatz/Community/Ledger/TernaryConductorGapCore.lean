import Collatz.Community.Ledger.TernaryConductorCore

namespace TernaryConductorGapCore

/-- Next staged slice, ternary conductor tail
(lean-8ff705ab8e89): finite hockey-stick instances.
`C(2,2)+C(3,2)+C(4,2) = C(5,3) = 10` and
`C(3,3)+C(4,3)+C(5,3) = C(6,4) = 15`; tail index
window `h ≤ j ≤ h + k` has width `k`. Mass estimate,
chart application and translated bounds unproved;
neither open step discharged, Collatz not proved. -/
theorem hockey_instances :
    Nat.choose 2 2 + Nat.choose 3 2 + Nat.choose 4 2
      = Nat.choose 5 3 ∧
    Nat.choose 3 3 + Nat.choose 4 3 + Nat.choose 5 3
      = Nat.choose 6 4 := by
  decide

theorem window_width {h k j : Nat} (h1 : h ≤ j)
    (h2 : j ≤ h + k) : j - h ≤ k := by omega

theorem package {h k j : Nat} (h1 : h ≤ j) (h2 : j ≤ h + k) :
    Nat.choose 5 3 = 10 ∧ j - h ≤ k :=
  ⟨by decide, window_width h1 h2⟩

end TernaryConductorGapCore
