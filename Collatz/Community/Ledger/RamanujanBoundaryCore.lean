import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.RamanujanBoundaryCore

/- Ramanujan dyadic imbalance core for lean-9ba9e1d5d13d.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem dyadic_double {x : ℚ} : 2 * x - x = x := by ring
theorem imbalance_split {a b : ℚ} : (a - b) + (b - a) = 0 := by ring
theorem boundary_bound {a b : ℚ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |a - b| ≤ 2 := by
  calc |a - b| ≤ |a| + |b| := abs_sub a b
    _ ≤ 1 + 1 := by linarith
    _ = 2 := by norm_num
theorem dyadic_scale {x : ℚ} (n : ℕ) : (2:ℚ)^n * x - (2:ℚ)^n * x = 0 := by
  ring
theorem half_imbalance {a b : ℚ} :
    (a + b) / 2 + (a - b) / 2 = a := by ring
theorem conductor_step {x : ℚ} (hx : 0 ≤ x) : x / 2 ≤ x := by linarith
theorem eq_faces {a b c : ℚ} (h : a = b + c) : a - c = b := by
  rw [h]; ring

end CollatzConjecture.RamanujanBoundaryCore
