import Mathlib

namespace CollatzConjecture.HighDepthSlack

/-- High-depth plate: ratio `D/B` between `295` and `7087` against ceiling
`2^30`, giving slack between `17.21` and `21.79` bits as stated.  Derivation
of the ratio range and the Shield-fee failure are explicit unproved inputs;
this file formalizes the slack arithmetic exactly. -/
theorem ceiling_value : (2 : ℕ) ^ 30 = 1073741824 := by norm_num

/-- At the top ratio `7087`, slack factor `2^30 / 7087` lies between
`2^17` and `2^18` (i.e. about `17.21` bits). -/
theorem slack_at_top :
    7087 * 2 ^ 17 < 2 ^ 30 ∧ 2 ^ 30 < 7087 * 2 ^ 18 := by norm_num

/-- At the bottom ratio `295`, slack factor `2^30 / 295` lies between
`2^21` and `2^22` (i.e. about `21.79` bits). -/
theorem slack_at_bottom :
    295 * 2 ^ 21 < 2 ^ 30 ∧ 2 ^ 30 < 295 * 2 ^ 22 := by norm_num

/-- For any ratio in `[295, 7087]`, the ceiling slack factor is trapped:
`ratio * 2^17 < 2^30` is not claimed at the bottom end; instead the uniform
statements are `ratio ≤ 7087 → ratio * 2^17 ≤ 7087 * 2^17 < 2^30` and
`295 ≤ ratio → 2^30 < 295 * 2^22 ≤ ratio * 2^22`. -/
theorem slack_uniform {ratio : ℕ} (hlo : 295 ≤ ratio) (hhi : ratio ≤ 7087) :
    ratio * 2 ^ 17 < 2 ^ 30 ∧ 2 ^ 30 < ratio * 2 ^ 22 := by
  constructor
  · calc ratio * 2 ^ 17 ≤ 7087 * 2 ^ 17 := by
          apply Nat.mul_le_mul_right; exact hhi
      _ < 2 ^ 30 := slack_at_top.1
  · calc (2 : ℕ) ^ 30 < 295 * 2 ^ 22 := slack_at_bottom.2
      _ ≤ ratio * 2 ^ 22 := by
          apply Nat.mul_le_mul_right; exact hlo

/-- Price is not binding in this range: even the largest ratio `7087` is
below the ceiling by a factor exceeding `2^17`, so a fee-1/discounted
purchase fits under the ceiling whenever the ratio bound holds. -/
theorem price_not_binding {ratio fee : ℕ} (hratio : ratio ≤ 7087)
    (hfee : fee ≤ 2 ^ 17) : ratio * fee < 2 ^ 30 := by
  calc ratio * fee ≤ 7087 * 2 ^ 17 := Nat.mul_le_mul hratio hfee
    _ < 2 ^ 30 := slack_at_top.1

/-- Threshold wall arithmetic: a fee above `2^22` cannot fit at any ratio
in the range, since `295 * 2^22 > 2^30`. -/
theorem fee_wall {ratio fee : ℕ} (hratio : 295 ≤ ratio) (hfee : 2 ^ 22 ≤ fee) :
    2 ^ 30 < ratio * fee := by
  calc (2 : ℕ) ^ 30 < 295 * 2 ^ 22 := slack_at_bottom.2
    _ ≤ ratio * fee := Nat.mul_le_mul hratio hfee

end CollatzConjecture.HighDepthSlack
