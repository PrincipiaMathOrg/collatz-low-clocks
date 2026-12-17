import Mathlib.Tactic

namespace CollatzConjecture.WXValuationSharpened

/-- Sharpened `W_X` valuation bound, integer form.

Interfaces (from the delegating part): `W_X = 2^(i0-1) * M_X / 3^(u+i0-2)`
in integer-equation form `hWX`; the `Z_3` integrality interface `hInt`
says the denominator divides `M_X`; positivity `hMX`; and the size bound
`W_X < 9 * 2^tau * (2/3)^i0` in integer form `hsize`.
Conclusions: `3^(u+i0-2) ∣ M_X`, `W_X = 2^(i0-1) * c` with `1 ≤ c`,
`tau > (i0-2) * log₂ 3 - 1` in integer form `3^(i0-2) < 2^(tau+1)`,
and `c * 3^i0 < 18 * 2^tau` (i.e. `c < 18 * 2^tau / 3^i0`). -/
theorem wx_valuation_sharpened {i0 u tau MX WX c : ℕ}
    (hi0 : 2 ≤ i0) (hMX : 0 < MX)
    (hWX : WX * 3^(u+i0-2) = 2^(i0-1) * MX)
    (hInt : MX = 3^(u+i0-2) * c)
    (hsize : WX * 3^i0 < 9 * 2^(tau+i0)) :
    3^(u+i0-2) ∣ MX ∧ WX = 2^(i0-1) * c ∧ 1 ≤ c ∧
      3^(i0-2) < 2^(tau+1) ∧ c * 3^i0 < 18 * 2^tau := by
  have hpow3 : (0:ℕ) < 3^(u+i0-2) := by positivity
  have hWXeq : WX = 2^(i0-1) * c := by
    have h1 : WX * 3^(u+i0-2) = (2^(i0-1) * c) * 3^(u+i0-2) := by
      rw [hWX, hInt]; ring
    exact Nat.eq_of_mul_eq_mul_right hpow3 h1
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc; simp at hInt; omega
    · omega
  have h2i0 : (2:ℕ)^i0 = 2 * 2^(i0-1) := by
    conv_lhs => rw [show i0 = (i0-1)+1 by omega]
    rw [pow_succ]; ring
  have hpos2 : (0:ℕ) < 2^(i0-1) := by positivity
  -- `c * 3^i0 < 18 * 2^tau` by cancelling `2^(i0-1)` in the size bound.
  have hc_bound : c * 3^i0 < 18 * 2^tau := by
    have key : 2^(i0-1) * (c * 3^i0) < 2^(i0-1) * (18 * 2^tau) := by
      have e1 : 2^(i0-1) * (c * 3^i0) = WX * 3^i0 := by rw [hWXeq]; ring
      have e2 : 2^(i0-1) * (18 * 2^tau) = 9 * 2^(tau+i0) := by
        rw [pow_add, h2i0]; ring
      rw [e1, e2]; exact hsize
    exact (Nat.mul_lt_mul_left hpos2).mp key
  -- `3^(i0-2) < 2^(tau+1)` by cancelling `2^(i0-1)` and `9`.
  have htau : 3^(i0-2) < 2^(tau+1) := by
    have h3 : (3:ℕ)^i0 = 9 * 3^(i0-2) := by
      conv_lhs => rw [show i0 = (i0-2)+2 by omega]
      rw [pow_add]; ring
    have hfactor : (2:ℕ)^(i0-1) ≤ 2^(i0-1) * c := Nat.le_mul_of_pos_right _ hc1
    have hge : 2^(i0-1) * 3^i0 ≤ WX * 3^i0 := by
      rw [hWXeq]
      exact Nat.mul_le_mul hfactor le_rfl
    have key : 2^(i0-1) * 3^i0 < 2^(i0-1) * (9 * 2^(tau+1)) := by
      have e2 : 2^(i0-1) * (9 * 2^(tau+1)) = 9 * 2^(tau+i0) := by
        rw [show tau+i0 = (tau+1)+(i0-1) by omega, pow_add]; ring
      rw [e2]
      exact hge.trans_lt hsize
    have step1 : 3^i0 < 9 * 2^(tau+1) := (Nat.mul_lt_mul_left hpos2).mp key
    rw [h3] at step1
    exact (Nat.mul_lt_mul_left (by norm_num : (0:ℕ) < 9)).mp step1
  exact ⟨⟨c, hInt⟩, hWXeq, hc1, htau, hc_bound⟩

#print axioms wx_valuation_sharpened

end CollatzConjecture.WXValuationSharpened
