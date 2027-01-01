import Mathlib
import Collatz.Community.Ledger.AfterTowerGuard

/-! # The k = 20 helper screen on the After tower inputs (n-676e6d7f94, test)

On the common inputs of `PowerOneHeight.After` (`w = 638 + 729 q`) and the tower core
(`w = 2^(3m) s - 1`) with `m ≥ 7`, put `c + 1 = (w + 1)/(9 · 2^20)`.  The quotient is integral,
`c > 0`, `c ≡ 1 (mod 9)` (as `2^20 ≡ 4` and `(w+1)/9 ≡ 8 mod 9`), and `699111 c < w`.
These are necessary screens only; contacts and eligibility at the original buyer are not claimed. -/

namespace CollatzConjecture.AfterTowerCandidate20


theorem candidate20 (q m s : ℕ) (hm : 7 ≤ m) (h : 2 ^ (3 * m) * s - 1 = 638 + 729 * q) :
    ∃ c : ℕ, 0 < c ∧ c % 9 = 1 ∧ 9437184 * (c + 1) = 639 + 729 * q ∧
      699111 * c < 638 + 729 * q := by
  obtain ⟨u, rfl⟩ := AfterTowerGuard.after_cofactor q m s h
  have e2 : (2 : ℕ) ^ (3 * m) = 2 ^ 20 * 2 ^ (3 * m - 20) := by
    rw [← pow_add]; congr 1; omega
  have e : 2 ^ (3 * m) * (9 * u) = 9437184 * (2 ^ (3 * m - 20) * u) := by rw [e2]; ring
  rw [e] at h
  generalize 2 ^ (3 * m - 20) * u = N at h
  exact ⟨N - 1, by omega, by omega, by omega, by omega⟩

end CollatzConjecture.AfterTowerCandidate20
