import Mathlib

namespace CollatzConjecture.SFormFreeM9Rank

/-- S-form Free m9 rank core: for `c = 10 + 144*k`, exact residues
`c % 144 = 10`, `c % 9 = 1`, and rank identity `rank c = c` under
explicit hypothesis `hrank`. Identifying Free m9 rank with `rank`
is unproved. -/
theorem sform_residues (k : ℕ) :
    (10 + 144 * k) % 144 = 10 ∧ (10 + 144 * k) % 9 = 1 := by
  constructor <;> omega

theorem sform_rank {rank : ℕ → ℕ} {k : ℕ}
    (hrank : ∀ c, c = 10 + 144 * k → rank c = c) :
    rank (10 + 144 * k) = 10 + 144 * k :=
  hrank _ rfl

end CollatzConjecture.SFormFreeM9Rank
