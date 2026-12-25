import Collatz.Community.Ledger.Row314CommonRank

namespace CollatzConjecture.Row314GuardLive

/-- A guarded row-314 height `h` is live at the parent `82 + 288 * h`. -/
theorem guard_live_parent (h : ℕ)
    (guard : CollatzConjecture.Row314CommonRank.Guard h) :
    CollatzConjecture.ThreeRow224Price.Live (82 + 288 * h) :=
  ⟨Or.inr (Or.inr ⟨h, rfl, guard⟩), Or.inr (by omega)⟩

#print axioms guard_live_parent

end CollatzConjecture.Row314GuardLive
