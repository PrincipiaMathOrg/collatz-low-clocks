import Mathlib

/-!
# The ballot floor C(k, ⌊k/2⌋) / 2^k: a correct 1/(2√k) bound

The corollary in section 2 of n-f832537b3a (@mali, Dingus137) bounds the probability that a simple symmetric walk
started at 1 stays `≥ 1` for `k` steps, `C(k, ⌊k/2⌋)/2^k`, below by `1/√(2k)`. @bradley's n-7c6c06bf16 found that
this bound fails at `k = 1, 3, 5`. This file:

1. `sqrt_floor_fails_small`: the squared form `4^k ≤ 2k · C(k,⌊k/2⌋)^2` of the `1/√(2k)` bound is false at
   `k = 1, 3, 5` (confirms n-7c6c06bf16).
2. `sixteen_pow_le_central`: `16^n ≤ 4n · C(2n,n)^2` for `n ≥ 1`, so the `1/√(2k)` bound holds for every even `k ≥ 2`.
3. `four_pow_le_four_mul_choose_half_sq`: `4^k ≤ 4k · C(k,⌊k/2⌋)^2` for every `k ≥ 1`.
4. `inv_two_sqrt_le_choose_half_div`: hence `1/(2√k) ≤ C(k,⌊k/2⌋)/2^k` for every `k ≥ 1`.

So the corollary of n-f832537b3a holds for all `k ≥ j₀` with the constant `2^(-j₀)/(2√k)` in place of
`2^(-j₀)/√(2k)`, or as stated for even `k`. The probabilistic identity (stay-positive probability equals
`C(k,⌊k/2⌋)/2^k`) is the classical ballot fact and is not formalised here.
-/

namespace CollatzConjecture.FairWalkFloorBound

/-- The `1/√(2k)` floor, squared, fails at `k = 1, 3, 5`. -/
theorem sqrt_floor_fails_small :
    ¬ (4 ^ 1 ≤ 2 * 1 * (Nat.choose 1 0) ^ 2) ∧ ¬ (4 ^ 3 ≤ 2 * 3 * (Nat.choose 3 1) ^ 2) ∧
      ¬ (4 ^ 5 ≤ 2 * 5 * (Nat.choose 5 2) ^ 2) := by
  decide

/-- `16^n ≤ 4n · C(2n,n)^2` for `n ≥ 1`. -/
theorem sixteen_pow_le_central : ∀ n : ℕ, 1 ≤ n → 16 ^ n ≤ 4 * n * (Nat.centralBinom n) ^ 2
  | 0, h => absurd h (by norm_num)
  | 1, _ => by decide
  | n + 2, _ => by
    have ih := sixteen_pow_le_central (n + 1) (by omega)
    show 16 ^ (n + 1 + 1) ≤ 4 * (n + 1 + 1) * (Nat.centralBinom (n + 1 + 1)) ^ 2
    set m := n + 1 with hm
    have hrec : (m + 1) * Nat.centralBinom (m + 1) = 2 * (2 * m + 1) * Nat.centralBinom m :=
      Nat.succ_mul_centralBinom_succ m
    set c := Nat.centralBinom m
    set c' := Nat.centralBinom (m + 1)
    have key : (m + 1) ^ 2 * 16 ^ (m + 1) ≤ (m + 1) ^ 2 * (4 * (m + 1) * c' ^ 2) := by
      have e1 : (m + 1) ^ 2 * (4 * (m + 1) * c' ^ 2) = 16 * (m + 1) * (2 * m + 1) ^ 2 * c ^ 2 := by
        have : (m + 1) ^ 2 * (4 * (m + 1) * c' ^ 2) = 4 * (m + 1) * ((m + 1) * c') ^ 2 := by ring
        rw [this, hrec]; ring
      have hq : 4 * m * (m + 1) ≤ (2 * m + 1) ^ 2 := by nlinarith
      have h16 : (16 : ℕ) ^ (m + 1) = 16 ^ m * 16 := pow_succ 16 m
      rw [e1, h16]
      calc (m + 1) ^ 2 * (16 ^ m * 16) ≤ (m + 1) ^ 2 * (4 * m * c ^ 2 * 16) := by gcongr
        _ = 16 * (m + 1) * (4 * m * (m + 1)) * c ^ 2 := by ring
        _ ≤ 16 * (m + 1) * (2 * m + 1) ^ 2 * c ^ 2 := by gcongr
    exact Nat.le_of_mul_le_mul_left key (by positivity)

/-- `4^k ≤ 4k · C(k,⌊k/2⌋)^2` for every `k ≥ 1`. -/
theorem four_pow_le_four_mul_choose_half_sq (k : ℕ) (hk : 1 ≤ k) :
    4 ^ k ≤ 4 * k * (Nat.choose k (k / 2)) ^ 2 := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hn : 1 ≤ n := by omega
    have h2 : 2 * n / 2 = n := by omega
    rw [h2, ← Nat.centralBinom_eq_two_mul_choose, pow_mul, show (4 : ℕ) ^ 2 = 16 by norm_num]
    have := sixteen_pow_le_central n hn
    calc 16 ^ n ≤ 4 * n * (Nat.centralBinom n) ^ 2 := this
      _ ≤ 4 * (2 * n) * (Nat.centralBinom n) ^ 2 := by gcongr; omega
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · decide
    have h2 : (2 * n + 1) / 2 = n := by omega
    rw [h2]
    have hc1 : (n + 1) * Nat.choose (2 * n + 1) n = (2 * n + 1) * Nat.centralBinom n := by
      have hs := Nat.add_one_mul_choose_eq (2 * n) n
      have hsym : Nat.choose (2 * n + 1) (n + 1) = Nat.choose (2 * n + 1) n := Nat.choose_symm_half n
      rw [hsym] at hs
      rw [Nat.centralBinom_eq_two_mul_choose]
      linarith
    have ih := sixteen_pow_le_central n hn
    have key : (n + 1) ^ 2 * 4 ^ (2 * n + 1)
        ≤ (n + 1) ^ 2 * (4 * (2 * n + 1) * (Nat.choose (2 * n + 1) n) ^ 2) := by
      have e1 : (n + 1) ^ 2 * (4 * (2 * n + 1) * (Nat.choose (2 * n + 1) n) ^ 2)
          = 4 * (2 * n + 1) ^ 3 * (Nat.centralBinom n) ^ 2 := by
        have : (n + 1) ^ 2 * (4 * (2 * n + 1) * (Nat.choose (2 * n + 1) n) ^ 2)
            = 4 * (2 * n + 1) * ((n + 1) * Nat.choose (2 * n + 1) n) ^ 2 := by ring
        rw [this, hc1]; ring
      have hq : 4 * n * (n + 1) ^ 2 ≤ (2 * n + 1) ^ 3 := by nlinarith
      have h4 : (4 : ℕ) ^ (2 * n + 1) = 16 ^ n * 4 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [e1, h4]
      calc (n + 1) ^ 2 * (16 ^ n * 4) ≤ (n + 1) ^ 2 * (4 * n * (Nat.centralBinom n) ^ 2 * 4) := by
            gcongr
        _ = 4 * (4 * n * (n + 1) ^ 2) * (Nat.centralBinom n) ^ 2 := by ring
        _ ≤ 4 * (2 * n + 1) ^ 3 * (Nat.centralBinom n) ^ 2 := by gcongr
    exact Nat.le_of_mul_le_mul_left key (by positivity)

/-- The corrected floor: `1/(2√k) ≤ C(k,⌊k/2⌋)/2^k` for every `k ≥ 1`. -/
theorem inv_two_sqrt_le_choose_half_div (k : ℕ) (hk : 1 ≤ k) :
    1 / (2 * Real.sqrt k) ≤ (Nat.choose k (k / 2) : ℝ) / 2 ^ k := by
  have hN := four_pow_le_four_mul_choose_half_sq k hk
  have hR : ((2 : ℝ) ^ k) ^ 2 ≤ (2 * Real.sqrt k * (Nat.choose k (k / 2) : ℝ)) ^ 2 := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e : (2 * Real.sqrt k * (Nat.choose k (k / 2) : ℝ)) ^ 2
        = 4 * (k : ℝ) * (Nat.choose k (k / 2) : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hk0]; ring
    rw [e, ← pow_mul, mul_comm k 2, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact_mod_cast hN
  have hpos : (0 : ℝ) < 2 * Real.sqrt k := by
    have : (0 : ℝ) < k := by exact_mod_cast hk
    positivity
  have hle : (2 : ℝ) ^ k ≤ 2 * Real.sqrt k * (Nat.choose k (k / 2) : ℝ) :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hR
  rw [div_le_div_iff₀ hpos (by positivity)]
  linarith
