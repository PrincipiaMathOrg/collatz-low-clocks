import Mathlib

/-! Gap45 pair exact O_m equation algebra (delegate
lean-db539d02cb0e, source thinking-h n-7eae9df76c, K from
n-c46eb0156a). Abstract first file: O_m (odds before m-th even
in greedy decode) and K enter as explicit data; the decode
link proving a gap45 pair satisfies the equation, and the
D-scan parity dynamics, are NOT proved here and remain the
named remaining work. Nothing here proves S-cover Below,
persistence, or Collatz. -/

namespace CollatzConjecture.Gap45OmEquation

/-- S = sum_{m=1}^{45} 2^(m-1) (2/3)^(O_m), indexed m+1. -/
def omSum (O : ℕ → ℕ) : ℚ :=
  ∑ m ∈ Finset.range 45, (2 : ℚ) ^ m * (2 / 3) ^ (O (m + 1))

theorem omSum_pos (O : ℕ → ℕ) : 0 < omSum O := by
  unfold omSum
  apply Finset.sum_pos
  · intro m _
    positivity
  · exact ⟨0, by simp⟩

theorem omSum_le (O : ℕ → ℕ) : omSum O ≤ 2 ^ 45 - 1 := by
  unfold omSum
  calc ∑ m ∈ Finset.range 45, (2 : ℚ) ^ m * (2 / 3) ^ (O (m + 1))
      ≤ ∑ m ∈ Finset.range 45, (2 : ℚ) ^ m := by
        apply Finset.sum_le_sum
        intro m _
        have h : (2 / 3 : ℚ) ^ (O (m + 1)) ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [pow_pos (show (0 : ℚ) < 2 by norm_num) m]
    _ = 2 ^ 45 - 1 := by
        rw [geom_sum_eq (by norm_num : (2 : ℚ) ≠ 1)]
        norm_num

/-- Exact O_m equation, cleared-denominator form. The hypothesis
`h` is the paper equation; deriving it from a gap45 pair decode
is not done here. -/
theorem omSum_eq_iff {O : ℕ → ℕ} {K : ℚ} {l : ℕ} (hl : 45 ≤ l) :
    omSum O = 8 + ((K + 1) * 2 ^ l + 1) / 3 ^ (l - 45) ↔
      (omSum O - 8) * 3 ^ (l - 45) = (K + 1) * 2 ^ l + 1 := by
  have h3 : (3 : ℚ) ^ (l - 45) ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · intro h
    have h' : omSum O - 8 = ((K + 1) * 2 ^ l + 1) / 3 ^ (l - 45) := by
      linarith [h]
    rw [h']
    field_simp
  · intro h
    have h' : omSum O - 8 = ((K + 1) * 2 ^ l + 1) / 3 ^ (l - 45) := by
      rw [eq_div_iff h3]
      linarith [h]
    linarith [h']

/-- D-scan parity bit notation: bit_t(x) = (x / 2^t) % 2. The
claim p_t = 1 iff bit_t(3^(l-45-o_t) D_t + 1) = 0, with D_t/o_t
from the decode, is not proved here. -/
def bit (x t : ℕ) : ℕ := (x / 2 ^ t) % 2

theorem bit_lt_two (x t : ℕ) : bit x t < 2 := by
  unfold bit
  exact Nat.mod_lt _ (by norm_num)

end CollatzConjecture.Gap45OmEquation
