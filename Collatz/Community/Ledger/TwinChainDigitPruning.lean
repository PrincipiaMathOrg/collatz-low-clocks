import Mathlib

/-! # Twin-chain digit updates: monotonicity, pruning, and the 17/18-transition minimum

Source n-3835b26978. Residues are refined by digit updates `r' = r + 3^A d` (`0 ≤ d < 3^a`).

* `step_ge`, `step_eq_iff`: `r ≤ r'`, and `r' = r` iff `d = 0` (the `d = 0` plateau);
* `ext_ge`, `prune`: along any sequence of updates the residue never decreases, so a prefix with
  `best ≤ r` excludes all of its extensions (completeness of branch-and-bound pruning);
* `root_17`, `root_18`: the exact minimum `r = 204549591652574059946638` satisfies
  `23^17 < r < 24^17` (root ≈ 23.51 at 17 transitions) and `19^18 < r < 20^18`
  (root ≈ 19.73 at 18 transitions, reached by a `d = 0` step); in particular `6^18 < r`.
Exactness of the minimum (the branch-and-bound enumeration) is not part of this file. -/

namespace CollatzConjecture.TwinChainDigitPruning

/-- Apply a list of digit updates `(A, d)`. -/
def ext : ℕ → List (ℕ × ℕ) → ℕ
  | r, [] => r
  | r, (A, d) :: L => ext (r + 3 ^ A * d) L

theorem step_ge (r A d : ℕ) : r ≤ r + 3 ^ A * d := Nat.le_add_right _ _

theorem step_eq_iff (r A d : ℕ) : r + 3 ^ A * d = r ↔ d = 0 := by
  constructor
  · intro h
    have h1 : 3 ^ A * d = 0 := by omega
    rcases Nat.mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 (pow_ne_zero _ (by norm_num))
    · exact h2
  · rintro rfl; simp

theorem ext_ge (r : ℕ) (L : List (ℕ × ℕ)) : r ≤ ext r L := by
  induction L generalizing r with
  | nil => exact le_rfl
  | cons p L ih =>
    obtain ⟨A, d⟩ := p
    exact (step_ge r A d).trans (ih _)

/-- Pruning is complete: once `best ≤ r`, no extension goes below `best`. -/
theorem prune (best r : ℕ) (h : best ≤ r) (L : List (ℕ × ℕ)) : best ≤ ext r L :=
  h.trans (ext_ge r L)

def rmin : ℕ := 204549591652574059946638

theorem root_17 : 23 ^ 17 < rmin ∧ rmin < 24 ^ 17 := by norm_num [rmin]

theorem root_18 : 19 ^ 18 < rmin ∧ rmin < 20 ^ 18 := by norm_num [rmin]

theorem above_six : 6 ^ 18 < rmin := by norm_num [rmin]

#print axioms prune

end CollatzConjecture.TwinChainDigitPruning
