import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.SpawnSeriesCore

/- Spawn series operator core for lean-1e2302e488d4.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem unroll_one {T p s : ℚ} : T * p + s - s = T * p := by ring
theorem unroll_two {T p s₁ s₂ : ℚ} :
    T * (T * p + s₁) + s₂ = T^2 * p + T * s₁ + s₂ := by ring
theorem unroll_three {T p s₁ s₂ s₃ : ℚ} :
    T * (T * (T * p + s₁) + s₂) + s₃
      = T^3 * p + T^2 * s₁ + T * s₂ + s₃ := by ring
theorem spawn_bound {T p s : ℚ} (hT : |T| ≤ 1) (hp : |p| ≤ 1)
    (hs : |s| ≤ 1) : |T * p + s| ≤ 2 := by
  calc |T * p + s| ≤ |T * p| + |s| := abs_add_le _ _
    _ ≤ 1 + 1 := by
        have h1 : |T * p| ≤ 1 := by
          rw [abs_mul]
          calc |T| * |p| ≤ 1 * 1 :=
                mul_le_mul hT hp (abs_nonneg p) (by norm_num)
            _ = 1 := one_mul 1
        linarith
    _ = 2 := by norm_num
theorem finite_sup_le {a b c : ℚ} (h1 : a ≤ c) (h2 : b ≤ c) :
    max a b ≤ c := max_le h1 h2
theorem spawn_nonneg {T p s : ℚ} (hT : 0 ≤ T) (hp : 0 ≤ p)
    (hs : 0 ≤ s) : 0 ≤ T * p + s := by positivity

end CollatzConjecture.SpawnSeriesCore
