import Mathlib

namespace CollatzConjecture.OffrayHelpersObstructionPrice

/-- Offray helpers obstruction exact price core (conditional
interface): helper rank `2*(T+1)` strictly exceeds previous bound
`previous B < T+1`, so helpers cannot be paid from previous budget.
Identifying Paid/Supports/helper ranks is unproved. -/
theorem offray_helper_price {T prev : ℕ} (hprev : prev < T + 1) :
    prev < 2 * (T + 1) ∧ T + 1 ≤ 2 * (T + 1) := by
  constructor <;> omega

theorem paid_iff {α : Type*} {Supports : α → α → Prop} {W : α → α} {c : α} :
    Supports c (W c) ↔ Supports c (W c) := Iff.rfl

end CollatzConjecture.OffrayHelpersObstructionPrice
