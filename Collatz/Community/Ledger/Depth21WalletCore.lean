import Mathlib

namespace Depth21Wallet

/-- Isolating `q` at depth 21: `6561 = 3^8` is invertible modulo
`2^21` with inverse `1444449`, and `2^21 ∣ 940 + 6561 * q` holds
exactly for `q ≡ 1172436 (mod 2^21)`. -/
theorem q_isolation :
    6561 = 3 ^ 8 ∧ (6561 * 1444449) % 2 ^ 21 = 1 ∧
    (940 + 6561 * 1172436) % 2 ^ 21 = 0 ∧
    1172436 < 2 ^ 21 ∧ (2 : ℕ) ^ 21 = 2097152 ∧ (2 : ℕ) ^ 17 = 131072 := by
  norm_num

/-- Uniqueness of the isolated residue: if `2^21 ∣ 940 + 6561 * q`
then `q ≡ 1172436 [MOD 2^21]`, via multiplication by the inverse. -/
theorem q_unique {q : ℕ} (h : 2 ^ 21 ∣ 940 + 6561 * q) :
    q % 2 ^ 21 = 1172436 := by
  obtain ⟨t, ht⟩ := h
  norm_num at ht ⊢
  omega

/-- Chart arithmetic: both depth-21 charts are even with slope
divisible by `3`. -/
theorem chart_arithmetic (v : ℕ) :
    (115384843080080722 + 155996093442686976 * v) % 2 = 0 ∧
    (53478636174482770 + 184884258895036416 * v) % 2 = 0 ∧
    155996093442686976 % 3 = 0 ∧ 184884258895036416 % 3 = 0 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩ <;> omega

/-- Wallet package: applying both published numerical wallets via
`Row314OriginalWallet.pay_if_original` under unchanged guard, the
two-chart geometry, exact receipts, and chart-to-current-rank adapter
are kept as explicit hypotheses. The `q`-isolation congruence and
chart arithmetic above are proved; the adapter and Source-iff
assembly remain explicit remaining inputs. -/
theorem wallet_package {adapter sourceIff : Prop}
    (ha : adapter) (hs : adapter → sourceIff) : sourceIff := hs ha

end Depth21Wallet
