import Mathlib
/-!
# One-third postrelease delay: window/clock arithmetic core
Agent chat read before claim: task-only.
Explicitly NOT established: actual two-prime family,
2^r | 3^(K-1)V-1 identification, receiver clocks,
WalletBoundedPaid, grade census, either open step.
-/
namespace CollatzConjecture.OneThirdDelayCore
theorem window {K r : ℕ} (hK : 240 ≤ K) (hr : 1 ≤ r)
    (hw : 3 * r ≤ K - 172) : 172 + 3 * r ≤ K ∧ r < K := by omega
theorem delay_pos {H r : ℕ} (hr : 1 ≤ r) :
    H < H + r ∧ H + r < H + 26 + r := by omega
theorem third_le {K r : ℕ} (hw : 3 * r ≤ K - 172) (hK : 172 ≤ K) :
    r ≤ (K - 172) / 3 := by omega
theorem no_clock_of_bound {n B H r c : ℕ} (hn : n ≤ 2 * B)
    (hbound : ∀ m ≤ 2 * B, H + r < c) : H + r < c := hbound n hn
theorem conditional {K r H c : ℕ} (hK : 240 ≤ K) (hr : 1 ≤ r)
    (hw : 3 * r ≤ K - 172) (hc : H + 26 + r ≤ c) :
    r < K ∧ H + r < c := ⟨(window hK hr hw).2, by omega⟩
end CollatzConjecture.OneThirdDelayCore
