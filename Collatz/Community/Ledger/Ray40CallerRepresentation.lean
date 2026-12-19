import Collatz.Community.Ledger.Row314Ray40ThreeGates

/-! # The obstructed h = 2 family as ray-40 callers

For `z ≥ 0`, `B(z) = 5576921113398906744762130 + 2^69 * 3^9 * z` is the
`Row314Ray40ThreeGates` caller value at `t(z) = 263878094281 + 2^39 * z`
(caller form `⟨27023769890578, 21134460321792⟩`), and it is the parent of
`h(z) = 19364309421523981752646 + 40343029289202789384192 * z`. So the
`Funded (t z)` antecedent of `Row314Ray40ThreeGates` is a genuine condition
on this family (`pay_of_funded`); membership and rank links stay unproved.
-/

namespace CollatzConjecture.Ray40CallerRepresentation

open ThreeHeightSixGateCertificates (value)
open Row314Ray40Expanded (caller)

/-- The obstructed family. -/
abbrev B (z : ℕ) : ℕ := 5576921113398906744762130 + 2 ^ 69 * 3 ^ 9 * z

/-- The caller index. -/
abbrev t (z : ℕ) : ℕ := 263878094281 + 2 ^ 39 * z

/-- The parent index. -/
abbrev h (z : ℕ) : ℕ := 19364309421523981752646 + 40343029289202789384192 * z

theorem caller_eq (z : ℕ) : value caller (t z) = B z := by
  show 27023769890578 + 21134460321792 * (263878094281 + 2 ^ 39 * z) = B z
  simp only [B]; ring

theorem parent_eq (z : ℕ) : Row314CommonRank.parent (h z) = B z := by
  show 82 + 288 * (19364309421523981752646 + 40343029289202789384192 * z) = B z
  simp only [B]; ring

theorem B_mod (z : ℕ) : B z % 288 = 82 := by
  rw [← parent_eq]; show (82 + 288 * h z) % 288 = 82; omega

/-- The gate payment specialised to the family: `Funded (t z)` plus the
`Below` hypothesis gives `Q` at `B z`. -/
theorem pay_of_funded {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (z : ℕ)
    (funds : Row314Ray40ThreeGates.Funded (t z))
    (below : Row314CommonRank.Below Row314ResidualBuyerRank.rank P (B z)) :
    ThreeLowPairRank.Q P (B z) := by
  rw [← caller_eq] at below ⊢
  exact Row314Ray40ThreeGates.pay inv funds below

end CollatzConjecture.Ray40CallerRepresentation
