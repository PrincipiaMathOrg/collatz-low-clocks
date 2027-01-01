import Mathlib

/-! # Tower lengths of the depth-four given-parent nodes (n-b7b10cd6d8)

Continues `GivenParentDepthFour`. For the three depth-four nodes (`k = 3m + r`), the
successor `z + 2^g s + 1` is divisible by `9` and by `27` exactly on these classes:
* `r = 0`: `m ≡ 4 (9)`, `m ≡ 13 (27)`;
* `r = 1`: `m ≡ 3 (9)`, `m ≡ 21 (27)`;
* `r = 2`: `m ≡ 8 (9)`, `m ≡ 8 (27)`. -/

namespace CollatzConjecture.GivenParentDepthFourTowers

theorem succ_r0 (m : ℕ) : 5953 + 2 ^ 13 * (32 * m) + 1 = 5954 + 262144 * m := by ring

theorem succ_r1 (m : ℕ) :
    825109 + 2 ^ 21 * (11 + 32 * m) + 1 = 23893782 + 67108864 * m := by ring

theorem succ_r2 (m : ℕ) : 1969 + 2 ^ 15 * (22 + 32 * m) + 1 = 722866 + 1048576 * m := by ring

theorem r0_nine (m : ℕ) : 9 ∣ 5954 + 262144 * m ↔ m % 9 = 4 := by omega
theorem r0_twentyseven (m : ℕ) : 27 ∣ 5954 + 262144 * m ↔ m % 27 = 13 := by omega
theorem r1_nine (m : ℕ) : 9 ∣ 23893782 + 67108864 * m ↔ m % 9 = 3 := by omega
theorem r1_twentyseven (m : ℕ) : 27 ∣ 23893782 + 67108864 * m ↔ m % 27 = 21 := by omega
theorem r2_nine (m : ℕ) : 9 ∣ 722866 + 1048576 * m ↔ m % 9 = 8 := by omega
theorem r2_twentyseven (m : ℕ) : 27 ∣ 722866 + 1048576 * m ↔ m % 27 = 8 := by omega

end CollatzConjecture.GivenParentDepthFourTowers
