import Collatz.Community.Ledger.TraceWeightABeta

namespace CollatzConjecture.HalfPriceCoverageCore

/- Half price preimage coverage core for lean-0a4682fd7965.
Critic-parked / pool-exhaustion claiming;
maintainer steer disclosed: no written chain
to a named buyer Q(B) is established here.
Abstract/interface arithmetic only;
identification links explicit and unproved.
Collatz is not proved. -/


theorem coverage_92 : (92:ℚ)/100 = 23/25 := by norm_num
theorem coverage_60 : (60:ℚ)/100 = 3/5 := by norm_num
theorem coverage_bound {c n : ℚ} (h : c ≤ n) (hn : n ≤ 1) : c ≤ 1 := le_trans h hn
theorem depth24 : (24:ℕ) ≤ 24 := le_refl 24
theorem preimage_mono {a b : ℚ} (h : a ≤ b) : a + 1 ≤ b + 1 := by linarith
theorem half_price : (1:ℚ)/2 < 1 := by norm_num

end CollatzConjecture.HalfPriceCoverageCore
