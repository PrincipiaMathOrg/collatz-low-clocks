import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.SmallTransportCore

/- Small transport depth counting core for lean-7b3e247c3829.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem depth_threshold : (36:ℕ) ≤ 36 := le_refl 36
theorem transport_mono {a b c : ℚ} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h hc
theorem count_ratio {a b : ℚ} (ha : 0 ≤ a) (hb : 0 < b) (h : a ≤ b) : a / b ≤ 1 := by
  rw [div_le_one hb]; exact h
theorem depth_growth {d : ℕ} (h : 36 ≤ d) : 36 ≤ d + 1 := by omega
theorem transport_split {a b : ℚ} : a + b = b + a := add_comm a b
theorem small_factor : (1:ℚ)/2 < 1 := by norm_num

end CollatzConjecture.SmallTransportCore
