import Mathlib
import Collatz.Community.Ledger.CycleProductBound
import Collatz.Community.Ledger.SlopeGrowthBound
import Collatz.Community.Ledger.ParityVectorBijection

/-! # Odd-step certificates for cycles above a level `m`

A shortcut cycle of period `k` with `e` odd steps, all of whose points are `≥ m`, has
`3^e < 2^k` and `2^k m^e ≤ (3m+1)^e`. `test m e` checks `2^(K-1) ≤ 3^e` and
`(3m+1)^e < 2^K m^e` at `K = kOf e ≈ ⌊e log₂ 3⌋ + 1`; the first part makes `K` the least
exponent with `3^e < 2^K`, so the second excludes every period (`test_spec`). Hence a run of
passing tests `0 < e < N` forces at least `N` odd steps (`odd_steps_ge`). Each test is a few
power computations, so long runs check quickly with `decide +kernel`, with no per-period table. -/

namespace CollatzConjecture.OddStepCertificate


open CollatzConjecture Finset

/-- `⌊e log₂ 3⌋ + 1`, from a 16-digit approximation; `test` re-checks it. -/
def kOf (e : ℕ) : ℕ := e * 1584962500721156 / 1000000000000000 + 1

/-- The certificate at level `m` for `e` odd steps. -/
def test (m e : ℕ) : Bool := 2 ^ (kOf e - 1) ≤ 3 ^ e && (3 * m + 1) ^ e < 2 ^ kOf e * m ^ e

theorem test_spec {m e K : ℕ} (ht : test m e = true) (h3 : 3 ^ e < 2 ^ K) :
    (3 * m + 1) ^ e < 2 ^ K * m ^ e := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ht
  obtain ⟨h1, h2⟩ := ht
  have hk : kOf e ≤ K := by
    by_contra h
    have : 2 ^ K ≤ 2 ^ (kOf e - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk))

/-- A shortcut cycle above `m` has at least `N` odd steps when the tests `0 < e < N` pass. -/
theorem odd_steps_ge {k n m N : ℕ} (hk : 0 < k) (hm1 : 1 ≤ m) (hc : shortcutStep^[k] n = n)
    (hm : ∀ i, m ≤ shortcutStep^[i] n) (hcert : ∀ e, 0 < e → e < N → test m e = true) :
    N ≤ ∑ i ∈ range k, shortcutStep^[i] n % 2 := by
  have hprod := CycleProductBound.cycle_pow_le hm1 hc fun i _ => hm i
  have h3 := SlopeGrowthBound.three_pow_lt_of_cycle hk hc
    (ParityVectorBijection.slope_eq_three_pow_sum k n)
  generalize ∑ i ∈ range k, shortcutStep^[i] n % 2 = e at hprod h3 ⊢
  by_contra hN
  rcases Nat.eq_zero_or_pos e with rfl | he
  · have h1 : 2 ^ k ≤ 1 := by simpa using hprod
    have := Nat.one_lt_two_pow (n := k) (by omega)
    omega
  · exact absurd hprod (not_le.2 (test_spec (hcert e he (by omega)) h3))

end CollatzConjecture.OddStepCertificate
