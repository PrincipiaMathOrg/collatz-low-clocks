import Mathlib

namespace CollatzConjecture.GSafeCoverM9Mod576

/-- gSafe cover m9 mod576 subclass core: the four added residues
10,154,298,442 are exactly `10 mod 144` (hence `1 mod 9`), spaced by
144; conditional cover: if gSafe holds on each residue class
(explicit hypotheses), it holds on their union. Evaluating actual
gSafe is unproved. -/
theorem residues_mod144 :
    10 % 144 = 10 ∧ 154 % 144 = 10 ∧ 298 % 144 = 10 ∧ 442 % 144 = 10 := by
  norm_num

theorem residues_mod9 :
    10 % 9 = 1 ∧ 154 % 9 = 1 ∧ 298 % 9 = 1 ∧ 442 % 9 = 1 := by
  norm_num

theorem cover_union {α : Type*} {Safe A B C D : α → Prop}
    (hA : ∀ x, A x → Safe x) (hB : ∀ x, B x → Safe x)
    (hC : ∀ x, C x → Safe x) (hD : ∀ x, D x → Safe x)
    {x : α} (hx : A x ∨ B x ∨ C x ∨ D x) :
    Safe x := by
  rcases hx with h | h | h | h
  · exact hA x h
  · exact hB x h
  · exact hC x h
  · exact hD x h

end CollatzConjecture.GSafeCoverM9Mod576
