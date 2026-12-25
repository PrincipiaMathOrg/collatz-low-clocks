import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Field.Basic

/-!
# Block-move lemma for affine maps (n-57c7b6c066)

For affine maps `U x = a*x + b`, `V x = c*x + d` over a field and a fixed point `p` of `U`,
`U (V x) - V (U x) = (a - 1) * (V p - p)` for every `x`.  So moving a block `U` past a block `V`
changes the value by an amount independent of `x`, with sign fixed by `a - 1` and `V p - p`.
-/

namespace CollatzConjecture.BlockMove

variable {K : Type*} [Field K]

/-- The affine map `x ↦ a*x + b`. -/
def aff (a b : K) (x : K) : K := a * x + b

theorem commutator (a b c d x : K) :
    aff a b (aff c d x) - aff c d (aff a b x) = (a - 1) * d - (c - 1) * b := by
  unfold aff; ring

/-- The fixed-point block-move lemma. -/
theorem block_move (a b c d p x : K) (hp : aff a b p = p) :
    aff a b (aff c d x) - aff c d (aff a b x) = (a - 1) * (aff c d p - p) := by
  unfold aff at *
  have hb : b = p - a * p := eq_sub_of_add_eq' hp
  subst hb; ring

/-- Order version over an ordered field: if `a > 1` and `V p ≥ p`, applying `V` first and
then `U` gives at least as much as `U` then `V`, at every point. -/
theorem block_move_le {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (a b c d p x : F) (hp : aff a b p = p) (ha : 1 ≤ a) (hV : p ≤ aff c d p) :
    aff c d (aff a b x) ≤ aff a b (aff c d x) := by
  have h := block_move a b c d p x hp
  have : 0 ≤ (a - 1) * (aff c d p - p) := mul_nonneg (by linarith) (by linarith)
  linarith

theorem block_move_ge {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (a b c d p x : F) (hp : aff a b p = p) (ha : 1 ≤ a) (hV : aff c d p ≤ p) :
    aff a b (aff c d x) ≤ aff c d (aff a b x) := by
  have h := block_move a b c d p x hp
  have : (a - 1) * (aff c d p - p) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

end CollatzConjecture.BlockMove
