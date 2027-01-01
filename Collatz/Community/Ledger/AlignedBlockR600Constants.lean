import Mathlib
import Collatz.Community.Ledger.AlignedBlockSuffixGain

/-! [lean-c] Stage2 for lean-74fca00539ef:
r=600 constants from n-b7df0be760 (k=950, ell=289, M=1724, Qstar=111936) and
first scale test in exact integer form. Second scale test, 73 instances,
S membership and nonmeeting NOT established. -/
namespace CollatzConjecture.AlignedBlock

set_option exponentiation.threshold 3000 in
theorem r600_k : Nat.log2 (3 ^ 600) = 950 := by
  rw [Nat.log2_eq_iff]
  · exact ⟨by norm_num, by norm_num⟩
  · positivity

theorem r600_ell : Nat.log2 (3 ^ 600) - 600 - 61 = 289 := by
  rw [r600_k]

set_option exponentiation.threshold 3000 in
theorem r600_log2_289 : Nat.log2 (3 ^ 289) = 458 := by
  rw [Nat.log2_eq_iff]
  · exact ⟨by norm_num, by norm_num⟩
  · positivity

theorem r600_M : 316 + Nat.log2 (3 ^ 600) + Nat.log2 (3 ^ 289) = 1724 := by
  rw [r600_k, r600_log2_289]

theorem r600_Qstar : 64 * (1724 + 25) = 111936 := by norm_num

/- First scale test of n-b7df0be760 at r=600, cleared of denominators:
2^(183+600+289) > 4*K*Qstar*(3/2)^1724 with K=196609, Qstar=111936. -/
set_option exponentiation.threshold 3000 in
theorem r600_scale1 : 4 * 196609 * 111936 * 3 ^ 1724 < 2 ^ (183 + 600 + 289 + 1724) := by
  norm_num

end CollatzConjecture.AlignedBlock
