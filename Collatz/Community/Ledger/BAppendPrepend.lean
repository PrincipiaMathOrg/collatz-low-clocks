import Mathlib

/-!
B append/prepend dynamics (abstract arithmetic).
Source part `lean-0f77afb72a4a`, note `n-e2738ab4b7`.
Word `pos` list, `c = sum_j 3^(d-1-j) 2^(pos j)`,
`B = c - 3^d`, formalized by head recursion
`cOf (p::ps) = 3^(length ps) * 2^p + cOf ps`.
Append: `B' = 3*B + 2^q`. Prepend-1: same `B`.
Abstract only; consumer bridge / Step / Q(B) not claimed.
Exclusion: B-spectrum shapes violating these identities
cannot arise from append/prepend word dynamics.
-/

namespace CollatzConjecture.BAppendPrepend

def cOf : List ℕ → ℕ
  | [] => 0
  | p :: ps => 3 ^ ps.length * 2 ^ p + cOf ps

def BOf (pos : List ℕ) : ℤ := (cOf pos : ℤ) - 3 ^ pos.length

theorem cOf_append (pos : List ℕ) (q : ℕ) :
    cOf (pos ++ [q]) = 3 * cOf pos + 2 ^ q := by
  induction pos with
  | nil => simp [cOf]
  | cons p ps ih =>
    simp only [List.cons_append, cOf, List.length_append,
      List.length_singleton] at ih ⊢
    rw [ih]
    ring

theorem BOf_append (pos : List ℕ) (q : ℕ) :
    BOf (pos ++ [q]) = 3 * BOf pos + 2 ^ q := by
  unfold BOf
  rw [cOf_append]
  simp [List.length_append]
  push_cast
  ring

theorem cOf_prepend_one (pos : List ℕ) :
    cOf (1 :: pos) = 2 * 3 ^ pos.length + cOf pos := by
  simp [cOf]
  ring

theorem BOf_prepend_one (pos : List ℕ) :
    BOf (1 :: pos) = BOf pos := by
  unfold BOf
  rw [cOf_prepend_one]
  simp
  push_cast
  ring

/-- Append sign consequence: `B ≥ 0` appends stay positive
for any q, and `B' > 3B`. -/
theorem BOf_append_gt (pos : List ℕ) (q : ℕ) :
    3 * BOf pos < BOf (pos ++ [q]) := by
  rw [BOf_append]
  have : (0 : ℤ) < 2 ^ q := by positivity
  linarith

end CollatzConjecture.BAppendPrepend
