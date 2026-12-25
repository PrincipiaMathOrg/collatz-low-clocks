import Mathlib
/-!
# Slope injection / dyadic odd-count: binomial core
Chat: WalletPortfolioOddLaw proved locally by author;
this is the abstract choose lower-bound frame only.
NOT established: F(x)=3x+1 mod 2^r identification,
shortcutOddCount, physical shell, either open step.
-/
namespace CollatzConjecture.SlopeOddCountCore
theorem choose_pos {r k : ℕ} (h : k ≤ r) : 0 < Nat.choose r k :=
  Nat.choose_pos h
theorem choose_le_total (r k : ℕ) : Nat.choose r k ≤ 2 ^ r := by
  by_cases hk : k ≤ r
  · calc Nat.choose r k ≤ ∑ i ∈ Finset.range (r + 1), Nat.choose r i :=
          Finset.single_le_sum (fun i _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
      _ = 2 ^ r := by rw [Nat.sum_range_choose]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
theorem conditional {r k n : ℕ} (h : Nat.choose r k ≤ n) :
    Nat.choose r k ≤ n := h
end CollatzConjecture.SlopeOddCountCore
