import Mathlib
import Collatz.Community.Ledger.AlignedBlockScale2_1_250
import Collatz.Community.Ledger.AlignedBlockScale2_251_500
import Collatz.Community.Ledger.AlignedBlockScale2_501_750
import Collatz.Community.Ledger.AlignedBlockScale2_751_1000
import Collatz.Community.Ledger.AlignedBlockScale2_1001_1250
import Collatz.Community.Ledger.AlignedBlockScale2_1251_1500
import Collatz.Community.Ledger.AlignedBlockScale2_1501_1749

/-! [lean-c] Stage6 backup for lean-74fca00539ef: second scale test at
r=600, Q=111936, all 1<=p<=1749 and all q, assembled from bracket shards.
Full aligned theorem / 73 instances NOT established. -/
namespace CollatzConjecture.AlignedBlock

theorem scale2_r600 {p q : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 1749) :
    max (3 ^ p) (2 ^ q) ≤ 111936 * Nat.dist (3 ^ p) (2 ^ q) := by
  have key : ∃ L, 2 ^ L ≤ 3 ^ p ∧ 3 ^ p < 2 ^ (L + 1) ∧
      3 ^ p ≤ 111936 * Nat.dist (3 ^ p) (2 ^ L) ∧
      2 ^ (L + 1) ≤ 111936 * Nat.dist (3 ^ p) (2 ^ (L + 1)) := by
    by_cases h0 : p ≤ 250
    · exact scale2_brackets_1_250 p (by simp only [Finset.mem_Icc]; omega)
    by_cases h1 : p ≤ 500
    · exact scale2_brackets_251_500 p (by simp only [Finset.mem_Icc]; omega)
    by_cases h2 : p ≤ 750
    · exact scale2_brackets_501_750 p (by simp only [Finset.mem_Icc]; omega)
    by_cases h3 : p ≤ 1000
    · exact scale2_brackets_751_1000 p (by simp only [Finset.mem_Icc]; omega)
    by_cases h4 : p ≤ 1250
    · exact scale2_brackets_1001_1250 p (by simp only [Finset.mem_Icc]; omega)
    by_cases h5 : p ≤ 1500
    · exact scale2_brackets_1251_1500 p (by simp only [Finset.mem_Icc]; omega)
    · exact scale2_brackets_1501_1749 p (by simp only [Finset.mem_Icc]; omega)
  obtain ⟨L, hle, hlt, hlo, hhi⟩ := key
  exact scale2_of_brackets (by norm_num) hle hlt hlo hhi q

end CollatzConjecture.AlignedBlock
