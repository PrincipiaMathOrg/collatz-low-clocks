import Mathlib
import Collatz.Community.Ledger.TwoLevelWindowCycle

/-!
# Two-level cycles: integer bounds on the rank vector from `K` and `S` alone (part 29, §1)

Rank model (`Y (n+K) = 2 Y n`, `Y (r+S) = 3 Y r + F r`, `F ∈ {1,2}`, `Y > 0` on ranks,
`K ≤ S < 2K`). Take a rank `n₀` maximizing `Y_n^K / 2^n` and its predecessor `p`
(`p + S = n₀ + qK`, `q ∈ {1,2}`), and put `u = 2^q Y_{n₀} = 3 Y_p + F_p`. Maximality gives
`2^S (u - 2)^K ≤ 3^K u^K` (`key_ineq`) and `Y_r^K 2^S ≤ u^K 2^r` for every rank `r`
(`rank_le`). Hence, if `3^K U^K < 2^S (U-2)^K` and `U^K ≤ 2^S B^K`, then `Y_0 < B` and every
`Y_r < 2B` (`y_bound`); `U` is about `2K/Λ` and `B` about `2^{1-σ} K/Λ`, `Λ = S ln 2 - K ln 3`.
The same hypothesis gives `3^K < 2^S`, so `3K ≤ 2S` (`three_two`).
-/

namespace CollatzConjecture.TwoLevelYBound

open Finset TwoLevelOneSign TwoLevelWindowCycle

/-- The predecessor data of a maximizing rank. -/
theorem max_data {K S : ℕ} (hK : 0 < K) (h1 : K ≤ S) (hS : S < 2 * K) {Y F : ℕ → ℤ}
    (hYd : ∀ n, Y (n + K) = 2 * Y n) (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r)
    (hF : ∀ r < K, F r = 1 ∨ F r = 2) (hpos : ∀ r < K, 0 < Y r)
    {n₀ : ℕ} (hn₀ : n₀ < K)
    (hmax : ∀ r < K, (Y r : ℚ) ^ K / 2 ^ r ≤ (Y n₀ : ℚ) ^ K / 2 ^ n₀) :
    ∃ q : ℕ, (2 : ℤ) ^ S * (2 ^ q * Y n₀ - 2) ^ K ≤ 3 ^ K * (2 ^ q * Y n₀) ^ K ∧
      ∀ r < K, Y r ^ K * 2 ^ S ≤ (2 ^ q * Y n₀) ^ K * 2 ^ r := by
  set p := back K S n₀ 1 with hp
  have hpK : p < K := back_lt hK n₀ 1
  have hT : (p + S) % K = n₀ := by
    rw [hp, back_succ (K := K) (S := S) (by omega), back_zero hn₀]
  have hstep := step_rank (S := S) hYd p
  unfold tr at hstep
  rw [hT] at hstep
  set q := (p + S) / K with hq
  have e1 : n₀ + K * q = p + S := by
    have := Nat.mod_add_div (p + S) K
    rw [hT] at this
    exact this
  have hrec' := hrec p hpK
  rw [hstep] at hrec'
  have hFp := hF p hpK
  have hy := hpos n₀ hn₀
  have hyp := hpos p hpK
  have hexp0 : (2 : ℤ) ^ S * 2 ^ p = 2 ^ n₀ * (2 ^ q) ^ K := by
    rw [← pow_add, ← pow_mul, ← pow_add]
    congr 1
    linarith [mul_comm K q]
  refine ⟨q, ?_, ?_⟩
  · have hA : (2 : ℤ) ^ q * Y n₀ - 2 ≤ 3 * Y p := by
      rcases hFp with h | h <;> rw [h] at hrec' <;> linarith
    have h2q : (1 : ℤ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
    have hA0 : (0 : ℤ) ≤ 2 ^ q * Y n₀ - 2 := by
      rcases hFp with h | h <;> rw [h] at hrec' <;> linarith
    have hApow := pow_le_pow_left₀ hA0 hA K
    have hm := hmax p hpK
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hm
    have hm' : Y p ^ K * 2 ^ n₀ ≤ Y n₀ ^ K * 2 ^ p := by exact_mod_cast hm
    have c1 : (2 : ℤ) ^ S * (2 ^ q * Y n₀ - 2) ^ K * 2 ^ n₀ ≤
        3 ^ K * (2 ^ q * Y n₀) ^ K * 2 ^ n₀ := by
      calc (2 : ℤ) ^ S * (2 ^ q * Y n₀ - 2) ^ K * 2 ^ n₀
          ≤ 2 ^ S * (3 * Y p) ^ K * 2 ^ n₀ := by gcongr
        _ = 3 ^ K * 2 ^ S * (Y p ^ K * 2 ^ n₀) := by ring
        _ ≤ 3 ^ K * 2 ^ S * (Y n₀ ^ K * 2 ^ p) := by gcongr
        _ = 3 ^ K * Y n₀ ^ K * (2 ^ S * 2 ^ p) := by ring
        _ = 3 ^ K * Y n₀ ^ K * (2 ^ n₀ * (2 ^ q) ^ K) := by rw [hexp0]
        _ = 3 ^ K * (2 ^ q * Y n₀) ^ K * 2 ^ n₀ := by ring
    exact le_of_mul_le_mul_right c1 (by positivity)
  · intro r hr
    have hm := hmax r hr
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hm
    have hm' : Y r ^ K * 2 ^ n₀ ≤ Y n₀ ^ K * 2 ^ r := by exact_mod_cast hm
    have hY0 : (0 : ℤ) ≤ Y r ^ K * 2 ^ S := by have := (hpos r hr).le; positivity
    calc Y r ^ K * 2 ^ S ≤ Y r ^ K * 2 ^ S * 2 ^ p :=
          le_mul_of_one_le_right hY0 (one_le_pow₀ (by norm_num))
      _ = Y r ^ K * 2 ^ n₀ * (2 ^ q) ^ K := by linear_combination (Y r ^ K) * hexp0
      _ ≤ Y n₀ ^ K * 2 ^ r * (2 ^ q) ^ K := by gcongr
      _ = (2 ^ q * Y n₀) ^ K * 2 ^ r := by ring

theorem lt_of_thresh {K S : ℕ} (hK : 0 < K) {U u : ℤ} (hU2 : 2 ≤ U)
    (hU : 3 ^ K * U ^ K < 2 ^ S * (U - 2) ^ K)
    (hu : (2 : ℤ) ^ S * (u - 2) ^ K ≤ 3 ^ K * u ^ K) (hu0 : 0 < u) : u < U := by
  by_contra hge
  push_neg at hge
  have b1 : (U - 2) * u ≤ (u - 2) * U := by nlinarith
  have b0 : (0 : ℤ) ≤ (U - 2) * u := mul_nonneg (by linarith) hu0.le
  have b2 := pow_le_pow_left₀ b0 b1 K
  rw [mul_pow, mul_pow] at b2
  have c : (2 : ℤ) ^ S * (U - 2) ^ K * u ^ K ≤ 3 ^ K * U ^ K * u ^ K := by
    calc (2 : ℤ) ^ S * (U - 2) ^ K * u ^ K = 2 ^ S * ((U - 2) ^ K * u ^ K) := by ring
      _ ≤ 2 ^ S * ((u - 2) ^ K * U ^ K) := by gcongr
      _ = 2 ^ S * (u - 2) ^ K * U ^ K := by ring
      _ ≤ 3 ^ K * u ^ K * U ^ K := by gcongr
      _ = 3 ^ K * U ^ K * u ^ K := by ring
  have f := le_of_mul_le_mul_right c (by positivity)
  linarith

/-- **Bounds on the rank vector**: `Y_0 < B` and `Y_r < 2B` on ranks. -/
theorem y_bound {K S : ℕ} (hK : 0 < K) (h1 : K ≤ S) (hS : S < 2 * K) {Y F : ℕ → ℤ}
    (hYd : ∀ n, Y (n + K) = 2 * Y n) (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r)
    (hF : ∀ r < K, F r = 1 ∨ F r = 2) (hpos : ∀ r < K, 0 < Y r) {U B : ℤ} (hU2 : 2 ≤ U)
    (hB0 : 0 ≤ B) (hU : 3 ^ K * U ^ K < 2 ^ S * (U - 2) ^ K) (hB : U ^ K ≤ 2 ^ S * B ^ K) :
    Y 0 < B ∧ ∀ r < K, Y r < 2 * B := by
  obtain ⟨n₀, hn₀, hmax⟩ := exists_max_image (range K) (fun n => (Y n : ℚ) ^ K / 2 ^ n)
    ⟨0, mem_range.2 hK⟩
  rw [mem_range] at hn₀
  obtain ⟨q, hk, hr⟩ := max_data hK h1 hS hYd hrec hF hpos hn₀
    (fun r hr => hmax r (mem_range.2 hr))
  have hu0 : (0 : ℤ) < 2 ^ q * Y n₀ := mul_pos (by positivity) (hpos n₀ hn₀)
  have hu := lt_of_thresh hK hU2 hU hk hu0
  have huK : (2 ^ q * Y n₀) ^ K < U ^ K := pow_lt_pow_left₀ hu hu0.le (by omega)
  constructor
  · have h0 := hr 0 hK
    rw [pow_zero, mul_one] at h0
    have : Y 0 ^ K * 2 ^ S < B ^ K * 2 ^ S := by linarith
    have := lt_of_mul_lt_mul_right this (by positivity)
    exact (pow_lt_pow_iff_left₀ (hpos 0 hK).le hB0 (by omega)).1 this
  · intro r hr'
    have h0 := hr r hr'
    have hpr : (2 : ℤ) ^ r ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hr'.le
    have : Y r ^ K * 2 ^ S < (2 * B) ^ K * 2 ^ S := by
      rw [mul_pow]
      calc Y r ^ K * 2 ^ S ≤ (2 ^ q * Y n₀) ^ K * 2 ^ r := h0
        _ ≤ (2 ^ q * Y n₀) ^ K * 2 ^ K := by gcongr
        _ < U ^ K * 2 ^ K := by gcongr
        _ ≤ 2 ^ S * B ^ K * 2 ^ K := by gcongr
        _ = 2 ^ K * B ^ K * 2 ^ S := by ring
    have := lt_of_mul_lt_mul_right this (by positivity)
    exact (pow_lt_pow_iff_left₀ (hpos r hr').le (by linarith) (by omega)).1 this

/-- `3^K U^K < 2^S (U-2)^K` forces `3K ≤ 2S`. -/
theorem three_two {K S : ℕ} {U : ℤ} (hU2 : 2 ≤ U) (hU : 3 ^ K * U ^ K < 2 ^ S * (U - 2) ^ K) :
    3 * K ≤ 2 * S := by
  have h1 : ((U - 2) ^ K : ℤ) ≤ U ^ K := pow_le_pow_left₀ (by linarith) (by linarith) K
  have h2 : (3 : ℤ) ^ K * U ^ K < 2 ^ S * U ^ K := by
    calc (3 : ℤ) ^ K * U ^ K < 2 ^ S * (U - 2) ^ K := hU
      _ ≤ 2 ^ S * U ^ K := by gcongr
  have h3 : (3 : ℤ) ^ K < 2 ^ S := lt_of_mul_lt_mul_right h2 (by positivity)
  have h4 : (3 : ℕ) ^ K < 2 ^ S := by exact_mod_cast h3
  by_contra hc
  push_neg at hc
  have h5 : (2 : ℕ) ^ (2 * S) < 2 ^ (3 * K) := Nat.pow_lt_pow_right (by norm_num) hc
  have h6 : (2 : ℕ) ^ (3 * K) ≤ 3 ^ (2 * K) := by
    rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) K
  have h7 : (2 ^ S) ^ 2 < (3 ^ K) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm S, mul_comm K]; exact lt_of_lt_of_le h5 h6
  have := (Nat.pow_lt_pow_iff_left (by norm_num)).1 h7
  omega

end CollatzConjecture.TwoLevelYBound
