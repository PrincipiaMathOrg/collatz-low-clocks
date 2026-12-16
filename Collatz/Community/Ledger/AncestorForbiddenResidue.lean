import Mathlib.Tactic

/-!
# Ancestor tree: forbidden residue and `a = 1` run length

Exact arithmetic core.  (1) `3 ∤ 3x+1` for every `x`: the
3-adic valuation `v3 (3x+1) = 0`, so no ancestor step can create
a factor `3` in `3x+1` (forbidden residue).  (2) An ancestor
`y = (2^a * x - 1)/3` integral forces `2^a * x ≡ 1 [MOD 3]`.
(3) An `a = 1` run (odd `x` with `(3x+1)/2` odd) continues iff
`x ≡ 3 [MOD 4]`, with next value `6k+5` for `x = 4k+3`.
-/

namespace CollatzConjecture.AncestorForbiddenResidue

theorem three_not_dvd (x : ℕ) : ¬ 3 ∣ 3 * x + 1 := by
  omega

theorem ancestor_congr {a x y : ℕ} (h : 3 * y + 1 = 2 ^ a * x) :
    2 ^ a * x % 3 = 1 := by
  omega

theorem run_continues_iff {x : ℕ} (hx : x % 2 = 1) :
    ((3 * x + 1) / 2) % 2 = 1 ↔ x % 4 = 3 := by
  omega

theorem run_next (k : ℕ) :
    (3 * (4 * k + 3) + 1) / 2 = 6 * k + 5 ∧ (6 * k + 5) % 2 = 1 := by
  constructor <;> omega

theorem run_stops (k : ℕ) :
    (3 * (4 * k + 1) + 1) / 2 = 6 * k + 2 ∧ (6 * k + 2) % 2 = 0 := by
  constructor <;> omega

#print axioms three_not_dvd
#print axioms run_continues_iff

end CollatzConjecture.AncestorForbiddenResidue
