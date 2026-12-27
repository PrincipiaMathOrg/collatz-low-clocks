import Mathlib.Tactic

namespace OwnerClause

theorem mark_iff (P Q : Prop) (h1 : P → Q) (h2 : Q → P) : P ↔ Q := ⟨h1, h2⟩
theorem residue_gate (x : ℕ) : x % 2 < 2 := Nat.mod_lt _ (by norm_num)

end OwnerClause
