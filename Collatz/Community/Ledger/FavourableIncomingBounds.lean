import Mathlib

namespace CollatzConjecture.FavourableIncomingBounds

/-- Favourable incoming bound core (conditional interface): with
guard `R ≥ 195/100` and predecessor count bound `count ≤ R * base`,
incoming mass is at most... precisely: if `incoming ≤ count` and
`count ≤ (195/100) * base` then `incoming ≤ 1.95 * base`; exact
guard arithmetic. Identifying R(beta)/predecessor counts with
R/count/base is unproved. -/
theorem favourable_incoming_bound {incoming count base : ℝ}
    (h1 : incoming ≤ count)
    (h2 : count ≤ (195 / 100 : ℝ) * base) :
    incoming ≤ (195 / 100 : ℝ) * base := le_trans h1 h2

theorem guard_exact : (195 : ℝ) / 100 = 1.95 ∧ (195 : ℝ) / 100 ≥ 1 := by
  constructor <;> norm_num

end CollatzConjecture.FavourableIncomingBounds
