import Mathlib.Tactic

/-!
# Clock-38 OwnOne w22 disjointness: finite core

Exact finite content of the delegated statement: the OwnOne screen
`w ≠ 91 [MOD 256]` and the chart screen `w = 22 [MOD 128]` are
disjoint in the sense that `w = 22 [MOD 128]` forces
`w % 256 ∈ {22, 150}`, hence `w % 256 ≠ 91`; conversely
`w % 256 = 91` forces `w % 128 = 91 ≠ 22`.  Also the replacement
receipt arithmetic `9B - 1` / `9d - 1` residue identities and the
equality-chain form of the replacement receipt.

Scope: chart definitions, the maps `T56/T97/T41`, and the tariff
bound are not supplied in the part goal; they remain explicit
inputs.  This certifies only the exact screen disjointness and
receipt arithmetic below.
-/

namespace CollatzConjecture.Clock38OwnOneDisjoint

/-- `w = 22 [MOD 128]` forces `w % 256 = 22 ∨ w % 256 = 150`. -/
theorem mod256_of_mod128 {w : ℕ} (h : w % 128 = 22) :
    w % 256 = 22 ∨ w % 256 = 150 := by
  omega

/-- The w22 chart screen implies the OwnOne screen `w % 256 ≠ 91`. -/
theorem ownOne_of_w22 {w : ℕ} (h : w % 128 = 22) : w % 256 ≠ 91 := by
  rcases mod256_of_mod128 h with h1 | h1 <;> omega

/-- Conversely `w % 256 = 91` excludes the w22 screen. -/
theorem not_w22_of_mod256 {w : ℕ} (h : w % 256 = 91) : w % 128 ≠ 22 := by
  omega

/-- The two screens are disjoint: no `w` has `w % 256 = 91` and
`w % 128 = 22` simultaneously. -/
theorem screens_disjoint (w : ℕ) : ¬ (w % 256 = 91 ∧ w % 128 = 22) := by
  rintro ⟨h1, h2⟩
  exact ownOne_of_w22 h2 h1

/-- Replacement receipt residue: `B = 82 + 288h` gives
`9B - 1 = 737 + 2592h`, in particular `(9B - 1) % 2592 = 737`. -/
theorem nineB_sub_one {B h : ℕ} (hB : B = 82 + 288 * h) :
    9 * B - 1 = 737 + 2592 * h ∧ (9 * B - 1) % 2592 = 737 := by
  constructor <;> omega

/-- Same receipt arithmetic for the replacement parameter `d`. -/
theorem nineD_sub_one {d h : ℕ} (hd : d = 82 + 288 * h) :
    9 * d - 1 = 737 + 2592 * h ∧ (9 * d - 1) % 2592 = 737 := by
  constructor <;> omega

/-- Replacement equality chain: if the two receipt values agree
with a common value, they agree with each other (the abstract form
of `T97 (9B-1) = T41 (9d-1)` via a shared receipt). -/
theorem replacement_chain {α : Type*} {a b c : α} (h1 : a = c) (h2 : b = c) :
    a = b := by
  rw [h1, h2]

/-- Tariff bound transport: a bound proved for the replacement
receipt value transfers across the equality chain. -/
theorem tariff_transport {x y t : ℕ} (h : x = y) (hb : y ≤ t) : x ≤ t := by
  omega

end CollatzConjecture.Clock38OwnOneDisjoint
