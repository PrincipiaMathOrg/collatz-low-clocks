import Collatz.Community.Ledger.TriplingShallowTiedProfiles
import Collatz.Community.Routes.TriplingDescent

/-!
# The tied shallow branch of the tripling descent route, reduced to its eight rows

`Routes.TriplingDescent.tied_shallowDepth` is `BranchStep 1 1`: the tied first break `g = a < s` at binary
depth `1 ≤ d ≤ 4`. The landed classification of that branch (`TriplingShallowTiedProfiles.of_branch_values`
and `.classify`) consumes exactly the fields of `JointBranch 1 1` together with `b % 9 = 1`, so the branch is
the eight arithmetic progressions of `TriplingShallowTiedProfiles.rows`. This file carries that classification
back to the route: `BranchStep 1 1` follows from one comparison per row, each stated at the route's own
induction wallet `shallowAdaptiveTriplingWeight` and with the route's own guards. Nothing here is charged, so
the obligations are exactly what the route needs and no rank is substituted.

The eight parents are `2 ^ r.d * (r.u0 + r.period * k)`: `262+576k`, `514+576k`, `388+1152k`, `460+576k`,
`280+1152k`, `136+1152k`, `784+2304k`, `1072+9216k`. `free_rows` records that the two rows no mask of the
adopted charged list meets are the clock-three profiles `(3; 2, 5)` and `(3; 3, 5)`.
-/

namespace CollatzConjecture.TriplingTiedShallowFrontier

open Routes.TriplingDescent
open TriplingShallowTiedProfiles (Row rows classify of_branch_values)

/-- The comparison obligation on one row of the tied shallow branch, at the route's own induction
wallet and with the route's own guards. -/
def RowStep (r : Row) : Prop := ∀ k : ℕ,
  0 < 2 ^ r.d * r.lower k → (2 ^ r.d * r.lower k) % 9 = 1 →
  ¬ TriplingShallowAdaptiveCovered (2 ^ r.d * r.lower k) →
  TriplingJointReturnRemaining (2 ^ r.d * r.lower k) →
  TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne (2 ^ r.d * r.lower k) →
  (ReachesOne (2 ^ r.d * r.lower k) ↔ ReachesOne (9 * (2 ^ r.d * r.lower k) - 1))

/-- The eight row obligations suffice for the open tied shallow branch `BranchStep 1 1`. -/
theorem branchStep_of_rows (step : ∀ r ∈ rows, RowStep r) : BranchStep 1 1 := by
  intro b pos adm cov rem branch below
  obtain ⟨d, u, g, v, s, t, a, z, pr, -, lower, ot, -, ref, oz, order, depth⟩ := branch
  have tie : g = a ∧ a < s := by rcases order with h | h | h <;> omega
  have hd : 1 ≤ d ∧ d ≤ 4 := by rcases depth with h | h | h <;> omega
  obtain ⟨r, hr, hdr, -, -, k, hu, -⟩ :=
    classify.mp (of_branch_values pr adm hd lower ot ref oz tie)
  have hb : b = 2 ^ r.d * r.lower k := by rw [pr.base, hdr, hu]
  rw [hb] at pos adm cov rem below ⊢
  exact step r hr k pos adm cov rem below

/-- The two rows that no mask of the adopted charged list meets are the clock-three profiles
`(3; 2, 5)` and `(3; 3, 5)`. -/
theorem free_rows : ∀ r ∈ rows, r.mask = none → r.g = 3 ∧ r.D = 5 ∧ (r.d = 2 ∨ r.d = 3) := by
  decide

#print axioms branchStep_of_rows
#print axioms free_rows

end CollatzConjecture.TriplingTiedShallowFrontier
