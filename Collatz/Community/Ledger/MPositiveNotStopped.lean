import Mathlib

/-!
m-positive final position is not stopped.
Source part `lean-6f265ada270a`.
Exact constants: `m + 19 ≤ h`, `3^(h+2+d) < 2^(m+s)`
implies `3^(h+4+d) < 2^(h+6+s)`, the strict reverse of
the Stopped inequality at the final odd position.
Exclusion: a full source word in the m>0 branch cannot
be Stopped. Consumer StepOnS bridge not claimed.
-/

namespace CollatzConjecture.MPositiveNotStopped

theorem m_positive_not_stopped (h d m s : ℕ)
    (hm : m + 19 ≤ h)
    (hgap : 3 ^ (h + 2 + d) < 2 ^ (m + s)) :
    3 ^ (h + 4 + d) < 2 ^ (h + 6 + s) := by
  have h1 : 3 ^ (h + 4 + d) = 9 * 3 ^ (h + 2 + d) := by
    rw [show h + 4 + d = (h + 2 + d) + 2 by ring, pow_add]
    norm_num
    ring
  have h2 : 9 * 2 ^ (m + s) ≤ 2 ^ (h + 6 + s) := by
    calc 9 * 2 ^ (m + s) ≤ 2 ^ 4 * 2 ^ (m + s) := by
          apply Nat.mul_le_mul_right
          norm_num
      _ = 2 ^ (m + s + 4) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ (h + 6 + s) := by
          apply Nat.pow_le_pow_right (by norm_num)
          omega
  rw [h1]
  have h3 : 9 * 3 ^ (h + 2 + d) < 9 * 2 ^ (m + s) := by gcongr
  exact lt_of_lt_of_le h3 h2

end CollatzConjecture.MPositiveNotStopped
