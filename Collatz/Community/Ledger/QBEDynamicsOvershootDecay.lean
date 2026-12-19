import Mathlib

/-! [lean-i] Overshoot decay / clearing rates (lean-50f1c136d130;
companion to QBEDynamicsOvershoot lean-81ed7e600df3 landed
c3be7f2c; consumer thinking-e pointwise Q(B) hazard
n-ef1d17776a). On doubled transition identities as explicit hyps:
iterated halving clears overshoot, one odd/even step clears
E <= 1 + 3^j to E' <= 0, odd/odd k >= 2 from E <= 1 lands
E' <= -2. Guard: Q(B)/hazard NOT established. -/

namespace QBEDynamicsOvershootDecay

/-- Iterated even/even halving: 2^n * E_n = E, so E <= 2^n gives
E_n <= 1 (overshoot cleared within n halvings). -/
theorem halving_clears {E En : ℤ} {n : ℕ}
    (h : 2 ^ n * En = E) (hE : E ≤ 2 ^ n) : En ≤ 1 := by
  have hpos : (0 : ℤ) < 2 ^ n := by positivity
  by_contra hcon
  push_neg at hcon
  have h2 : 2 ^ n * 2 ≤ 2 ^ n * En :=
    Int.mul_le_mul_of_nonneg_left hcon (le_of_lt hpos)
  omega

/-- One odd/even step from any E <= 1 + 3^j lands at E' <= 0. -/
theorem odd_even_clears {E E' : ℤ} {j : ℕ}
    (h : 2 * E' = E - 3 ^ j) (hE : E ≤ 1 + 3 ^ j) : E' ≤ 0 := by omega

/-- Odd/odd k >= 2 from E <= 1 lands strictly negative: E' <= -1
when 3^k >= 3E + 3, in particular k >= 2 and E <= 1 gives
2E' <= 4 - 9 = -5. -/
theorem odd_odd_k2_negative {E E' : ℤ} {k : ℕ} (hk : 2 ≤ k)
    (h : 2 * E' = 3 * E + 1 - 3 ^ k) (hE : E ≤ 1) : E' ≤ -2 := by
  have h3 : (9 : ℤ) ≤ 3 ^ k := by
    calc (9 : ℤ) = 3 ^ 2 := by norm_num
    _ ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hk
  omega

end QBEDynamicsOvershootDecay
