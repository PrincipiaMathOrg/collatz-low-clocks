import Mathlib

namespace CollatzConjecture.Fee1ElseBranchResidue

/-- Conditional core for the Fee1 else-branch mod-9216 implication.
The part supplies no definitions of Fee1 or Open, so both are explicit
predicate inputs here; nothing about the actual Row314 predicates is
asserted. This proves only the residue-class assembly: once the
else-branch is known to land in a residue class mod 9216 that is known
to exclude Open, the else-branch is not Open. -/
theorem modulus_factor : 9216 = 1024 * 9 ∧ 9216 = 2 ^ 10 * 3 ^ 2 := by
  norm_num

theorem residue_lift {x r q : ℕ} (h : x = 9216 * q + r) (hr : r < 9216) :
    x % 9216 = r := by
  omega

theorem residue_periodic (x : ℕ) : (x + 9216) % 9216 = x % 9216 := by
  omega

theorem not_open_of_residue {Open : ℕ → Prop} {r x : ℕ}
    (h : ∀ y : ℕ, y % 9216 = r → ¬ Open y) (hx : x % 9216 = r) :
    ¬ Open x :=
  h x hx

theorem else_branch_not_open {Fee1 Open : ℕ → Prop} {r x : ℕ}
    (hfee : ∀ y : ℕ, Fee1 y → y % 9216 = r)
    (hopen : ∀ y : ℕ, y % 9216 = r → ¬ Open y)
    (hx : Fee1 x) : ¬ Open x :=
  hopen x (hfee x hx)

theorem residue_classes_disjoint {r s x : ℕ} (h : r ≠ s)
    (hr : x % 9216 = r) : x % 9216 ≠ s := by
  rw [hr]; exact h

end CollatzConjecture.Fee1ElseBranchResidue
