import Mathlib

/-!
# Binary-only ordinary cash receiver (n-634aa2d732)

* `ones_run`: `T^[k](2^k m − 1) = 3^k m − 1` for `m > 0`, by `k` ordinary odd steps. With
  `X + 1 = 3^ℓ m` this is `T^ℓ(y) = X` for `y = 2^ℓ (X+1)/3^ℓ − 1`; with `ℓ = L` and
  `X = 2^L r_c − 1` it reads the helper upper arm.
* `clock_exists`: a positive `b` with `2^b ≡ 1 (mod 3^ℓ)` (so also `2^(−b) ≡ 1`).
* `odd_slope_exists`: the binary condition on `Y = A + β z` with `β` odd is solvable in `z`.
* `price35`, `receiver_pays`: `6K·2^35 < 3^35` and, for `X ≤ 6B`, `K·y < B` with `K = 196609`.
* `helper_pays`: `c ≤ (2/3)^(h+5) X`, `h ≥ 78`, `X ≤ 6B` give `9Kc < B`.
-/

namespace CollatzConjecture.BinaryCashReceiver

/-- The shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

/-- A run of ordinary odd steps: `T^[k](2^k m − 1) = 3^k m − 1` for `m > 0`. -/
theorem ones_run : ∀ k m, 0 < m → T^[k] (2 ^ k * m - 1) = 3 ^ k * m - 1
  | 0, m, _ => by simp
  | k + 1, m, hm => by
    have hP : 0 < 2 ^ k * m := by positivity
    have h1 : 2 ^ (k + 1) * m - 1 = 2 * (2 ^ k * m) - 1 := by
      rw [pow_succ, mul_comm (2 ^ k) 2, mul_assoc]
    have hT : T (2 ^ (k + 1) * m - 1) = 2 ^ k * (3 * m) - 1 := by
      rw [h1, show 2 ^ k * (3 * m) = 3 * (2 ^ k * m) by ring]
      unfold T
      generalize 2 ^ k * m = P at hP ⊢
      split_ifs <;> omega
    rw [Function.iterate_succ_apply, hT, ones_run k (3 * m) (by omega)]
    congr 1
    ring

/-- The receiver: if `X + 1 = 3^ℓ m` with `m > 0` then `y = 2^ℓ m − 1` reaches `X` after
exactly `ℓ` ordinary odd steps. -/
theorem receiver_hits {X m ℓ : ℕ} (hm : 0 < m) (hX : X + 1 = 3 ^ ℓ * m) :
    T^[ℓ] (2 ^ ℓ * m - 1) = X := by
  rw [ones_run ℓ m hm]; omega

/-- Every step of that run is odd (an ordinary odd step). -/
theorem ones_run_odd {k m : ℕ} (hm : 0 < m) {i : ℕ} (hi : i < k) :
    T^[i] (2 ^ k * m - 1) % 2 = 1 := by
  have hk : 2 ^ k * m = 2 ^ i * (2 ^ (k - i) * m) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi.le]
  rw [hk, ones_run i _ (by positivity)]
  have : 0 < k - i := by omega
  obtain ⟨j, hj⟩ : ∃ j, k - i = j + 1 := ⟨k - i - 1, by omega⟩
  rw [hj, pow_succ]
  have hpos : 0 < 3 ^ i * (2 ^ j * m) := by positivity
  have : 3 ^ i * (2 ^ j * 2 * m) = 2 * (3 ^ i * (2 ^ j * m)) := by ring
  rw [this]
  omega

/-- A positive clock `b` with `2^b ≡ 1 (mod 3^ℓ)`. -/
theorem clock_exists (ℓ : ℕ) : ∃ b, 0 < b ∧ 2 ^ b ≡ 1 [MOD 3 ^ ℓ] := by
  refine ⟨Nat.totient (3 ^ ℓ), Nat.totient_pos.2 (by positivity), ?_⟩
  exact Nat.ModEq.pow_totient (Nat.Coprime.pow_right ℓ (by norm_num))

/-- The binary condition on an affine endpoint with odd slope is solvable. -/
theorem odd_slope_exists {β : ℤ} (hβ : Odd β) (γ : ℤ) (e : ℕ) :
    ∃ z : ℤ, (2 : ℤ) ^ e ∣ β * z + γ := by
  obtain ⟨k, rfl⟩ := hβ
  have hc : IsCoprime ((2 : ℤ) ^ e) (2 * k + 1) :=
    (show IsCoprime (2 : ℤ) (2 * k + 1) from ⟨-k, 1, by ring⟩).pow_left
  obtain ⟨u, v, h⟩ := hc
  exact ⟨-γ * v, γ * u, by linear_combination (-γ) * h⟩

/-- `6K·2^35 < 3^35` for `K = 196609`. -/
theorem price35 : 6 * 196609 * 2 ^ 35 < 3 ^ 35 := by norm_num

/-- The ordinary receiver pays: for `X ≤ 6B`, `K·(2^35 (X+1)/3^35 − 1) < B`. -/
theorem receiver_pays (B X : ℚ) (hB : 0 < B) (hX : X ≤ 6 * B) :
    196609 * (2 ^ 35 * (X + 1) / 3 ^ 35 - 1) < B := by
  have e : (196609 : ℚ) * (2 ^ 35 * (X + 1) / 3 ^ 35 - 1)
      = (196609 * 2 ^ 35 / 3 ^ 35) * X + ((196609 * 2 ^ 35 / 3 ^ 35) - 196609) := by ring
  rw [e]
  have hc0 : (0 : ℚ) ≤ 196609 * 2 ^ 35 / 3 ^ 35 := by positivity
  have h1 : (196609 * 2 ^ 35 / 3 ^ 35 : ℚ) * 6 < 1 := by norm_num
  have h2 := mul_le_mul_of_nonneg_left hX hc0
  have h3 : (196609 * 2 ^ 35 / 3 ^ 35 : ℚ) - 196609 < 0 := by norm_num
  have h4 := mul_lt_mul_of_pos_right h1 hB
  nlinarith

/-- Physical variant: the earlier helper pays at full price, `9Kc < B`. -/
theorem helper_pays (B X c : ℚ) (h : ℕ) (hh : 78 ≤ h) (hB : 0 < B) (hX0 : 0 ≤ X)
    (hX : X ≤ 6 * B) (hc : c ≤ (2 / 3) ^ (h + 5) * X) : 9 * 196609 * c < B := by
  have hp : ((2 : ℚ) / 3) ^ (h + 5) ≤ (2 / 3) ^ 83 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hp0 : (0 : ℚ) ≤ (2 / 3) ^ (h + 5) := by positivity
  have h1 : (2 / 3 : ℚ) ^ (h + 5) * X ≤ (2 / 3) ^ 83 * (6 * B) :=
    mul_le_mul hp hX hX0 (by positivity)
  have h2 : (9 * 196609 : ℚ) * ((2 / 3) ^ 83 * 6) < 1 := by norm_num
  have h3 := mul_lt_mul_of_pos_right h2 hB
  nlinarith

end CollatzConjecture.BinaryCashReceiver
