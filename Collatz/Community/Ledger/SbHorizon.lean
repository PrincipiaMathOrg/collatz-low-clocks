import Mathlib

/-!
# The size-cap horizon `H(G)` (part lean-4e175e88b526)

For `G : ℕ` let `L G` be the least `l` with `3^(G+5) < 2^(G+l+6)`, and `H G = G + 5 + L G`.
This is the horizon in the size-capped `oorWitness` regime for `sb = 39 + 576k`
(see `SbProgressionRun`). The least such `l` always exists: `l = G + 5` works, since
`3^(G+5) < 4^(G+5) ≤ 2^(2G+11)`. `L` is sharp by construction (`L_spec`).

Values: `H 77 = 129` (`L 77 = 47`) and `H 818 = 1304` (`L 818 = 481`), by kernel evaluation of
both sides of the minimality condition.

The CRT counterexample family of the source part is not formalized here.
-/

namespace CollatzConjecture.SbHorizon

theorem exists_l (G : ℕ) : ∃ l, 3 ^ (G + 5) < 2 ^ (G + l + 6) := by
  refine ⟨G + 5, ?_⟩
  calc 3 ^ (G + 5) < 4 ^ (G + 5) := Nat.pow_lt_pow_left (by norm_num) (by omega)
    _ = 2 ^ (2 * (G + 5)) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ (G + (G + 5) + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The least `l` with `3^(G+5) < 2^(G+l+6)`. -/
noncomputable def L (G : ℕ) : ℕ := Nat.find (exists_l G)

/-- The horizon. -/
noncomputable def H (G : ℕ) : ℕ := G + 5 + L G

theorem L_spec (G : ℕ) :
    3 ^ (G + 5) < 2 ^ (G + L G + 6) ∧ ∀ l < L G, 2 ^ (G + l + 6) ≤ 3 ^ (G + 5) :=
  ⟨Nat.find_spec (exists_l G), fun l hl => not_lt.mp (Nat.find_min (exists_l G) hl)⟩

theorem L_eq {G l : ℕ} (hit : 3 ^ (G + 5) < 2 ^ (G + l + 6))
    (miss : ∀ m < l, 2 ^ (G + m + 6) ≤ 3 ^ (G + 5)) : L G = l :=
  (Nat.find_eq_iff (exists_l G)).mpr ⟨hit, fun m hm => not_lt.mpr (miss m hm)⟩

theorem L_77 : L 77 = 47 := L_eq (by decide +kernel) (by decide +kernel)

theorem H_77 : H 77 = 129 := by rw [H, L_77]

set_option maxRecDepth 100000 in
theorem L_818 : L 818 = 481 := L_eq (by decide +kernel) (by decide +kernel)

theorem H_818 : H 818 = 1304 := by rw [H, L_818]

end CollatzConjecture.SbHorizon
