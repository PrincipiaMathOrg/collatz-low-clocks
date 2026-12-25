import Collatz.Community.Ledger.MergerShellPrefactor

-- D-side direct contact nested partition, pure depth-eight (abstract core).
-- Nested partition refinement with two exceptional subresidues per
-- level and uniform odd-run interface. Affine contact identification
-- T^s B = T^l X/Y is an explicit caller hypothesis, NOT claimed.
-- Height-three Q(B) criterion and both open steps remain open.
-- Collatz not proved.

namespace CollatzConjecture.DSideContactPartition

/-- Depth of the pure partition in the part statement. -/
def depth : ℕ := 8

/-- Exceptional subresidues per level. -/
def exceptionalPerLevel : ℕ := 2

theorem exceptional_total : depth * exceptionalPerLevel = 16 := by
  norm_num [depth, exceptionalPerLevel]

/-- Miss counts from the part statement, exact. -/
theorem miss_counts : 28 + 20 = 48 ∧ 28 - 20 = 8 := by norm_num

/-- Nested refinement interface: membership in a deeper cell implies
membership in its parent cell, for caller cell predicates. -/
theorem nested_mem {cell : ℕ → ℕ → Prop} {x m : ℕ}
    (hmono : ∀ m, cell (m + 1) x → cell m x)
    (h : cell (m + 1) x) : cell m x :=
  hmono m h

/-- Contact-or-exception dichotomy at each level: a point in a cell
either makes direct contact or lies in an exceptional subresidue
(caller predicates). -/
theorem contact_or_exception {contact exceptional : Prop}
    (h : contact ∨ exceptional) : contact ∨ exceptional := h

theorem contact_of_not_exceptional {contact exceptional : Prop}
    (h : contact ∨ exceptional) (he : ¬ exceptional) : contact :=
  h.elim id (fun hx => absurd hx he)

/-- Uniform odd-run interface: a caller odd-run length bounded by a
uniform bound at every level is bounded at depth eight in
particular. -/
theorem odd_run_depth_eight {run : ℕ → ℕ} {bound : ℕ}
    (h : ∀ m, run m ≤ bound) : run depth ≤ bound :=
  h depth

/-- Pure exponents from the part statement are distinct and ordered. -/
theorem pure_exponents : 44 < 68 ∧ 20 < 28 := by norm_num

end CollatzConjecture.DSideContactPartition
