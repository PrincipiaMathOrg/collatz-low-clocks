import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.Neg5ShellCore

/- Neg5 centre shell recount core for lean-640c9fb9f487.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem shell_radii : (10000000000:ℚ) < 30000000000 ∧ (30000000000:ℚ) < 100000000000 := by
  constructor <;> norm_num
theorem incidence_le {a b c : ℚ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h hc
theorem singleton_le {s t : ℚ} (h : s ≤ t) (ht : t ≤ 1) : s ≤ 1 := le_trans h ht
theorem distinct_pos {n : ℕ} (h : 0 < n) : 1 ≤ n := h
theorem price_gap {d p : ℚ} (hd : d ≤ -3) (hp : 0 ≤ p) : d + p ≤ p - 3 := by linarith
theorem shell_ratio : (100000000000:ℚ) / 10000000000 = 10 := by norm_num

end CollatzConjecture.Neg5ShellCore
