import Mathlib
import Collatz.Community.Ledger.CycleBounds

/-!
# A decidable no-cycle criterion for a fixed number of odd steps

`nat_upper`: a positive cycle staying `≥ N` has `N^K 2^p ≤ (3N+1)^K` (from `RatioUpper`).
`p_ge`: and `Nat.log 2 (3^K) < p` (from `StrictCarry`).
`no_cycle_crit`: if `(3N+1)^K < N^K · 2^(log₂(3^K)+1)` (a closed natural-number inequality,
checkable by `decide`/`norm_num` for concrete `K, N`), then no positive cycle staying `≥ N`
has exactly `K` odd steps per period.
-/

namespace CollatzConjecture.CycleCriterion


open CollatzConjecture.SignedPrefixGate

theorem nat_upper (N : ℕ) (hN : 1 ≤ N) {p x : ℕ} (hp : 1 ≤ p) (hx0 : 0 < x)
    (hx : shortcutStep^[p] x = x) (horb : ∀ i < p, N ≤ shortcutStep^[i] x) :
    N ^ oddCount p x * 2 ^ p ≤ (3 * N + 1) ^ oddCount p x := by
  obtain ⟨-, -, hhi⟩ := CycleBounds.cycle_freq N hN hp hx0 hx horb
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (3 + 1 / (N : ℝ)) * N = 3 * N + 1 := by field_simp
  have h2 : (N : ℝ) ^ oddCount p x * 2 ^ p ≤ (3 * (N : ℝ) + 1) ^ oddCount p x := by
    rw [← e, mul_pow, mul_comm ((3 + 1 / (N : ℝ)) ^ oddCount p x)]
    exact mul_le_mul_of_nonneg_left hhi (by positivity)
  exact_mod_cast h2

theorem p_ge {p x : ℕ} (hx : shortcutStep^[p] x = x) (hK : 1 ≤ oddCount p x) :
    Nat.log 2 (3 ^ oddCount p x) < p :=
  (Nat.log_lt_iff_lt_pow (by norm_num) (by positivity)).mpr (StrictCarry.cycle_pow hx hK)

theorem no_cycle_crit (N K : ℕ) (hN : 1 ≤ N)
    (hcrit : (3 * N + 1) ^ K < N ^ K * 2 ^ (Nat.log 2 (3 ^ K) + 1)) {p x : ℕ} (hp : 1 ≤ p)
    (hx0 : 0 < x) (hx : shortcutStep^[p] x = x) (horb : ∀ i < p, N ≤ shortcutStep^[i] x) :
    oddCount p x ≠ K := by
  intro hK
  obtain ⟨h1, -, -⟩ := CycleBounds.cycle_freq N hN hp hx0 hx horb
  have hu := nat_upper N hN hp hx0 hx horb
  have hl := p_ge hx h1
  rw [hK] at hu hl
  have hpow : 2 ^ (Nat.log 2 (3 ^ K) + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hl
  have := Nat.mul_le_mul_left (N ^ K) hpow
  omega

end CollatzConjecture.CycleCriterion
