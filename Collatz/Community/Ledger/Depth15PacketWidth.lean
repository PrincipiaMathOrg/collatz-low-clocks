import Mathlib

/-! Depth-15 integer-centre packet width bound `D ≥ 19` (note n-1c444539ba).

Self-contained finite core: both-arm contact inequalities (derived below
from affine contact equations plus the offset bound `4c ≤ 3^o 2^i`) force
the centre differences, which are explicit constants modulo
`S = 184884258895036416`, to be small; exact distance minima over
`1 ≤ d ≤ 18` (the only range needed, by contradiction from `D ≤ 18`)
contradict this.  No `Row314Depth15PositivePairs.Contact` definition is
landed, so contact data enters as explicit hypotheses. -/
namespace CollatzConjecture.Depth15PacketWidth

def B0 : ℤ := 126768278387294290
def S : ℤ := 184884258895036416

/-- Distance from `c` to the lattice `S * ℤ`. -/
def distS (c : ℤ) : ℤ := min (c % S) (S - c % S)

theorem distS_le (c k : ℤ) : distS c ≤ |c + S * k| := by
  have hS : 0 < S := by norm_num [S]
  have hr : 0 ≤ c % S := Int.emod_nonneg c (ne_of_gt hS)
  have hr2 : c % S < S := Int.emod_lt_of_pos c hS
  obtain ⟨t, ht⟩ : ∃ t : ℤ, c + S * k = c % S + S * t := by
    refine ⟨c / S + k, ?_⟩
    unfold S
    omega
  rw [ht]
  unfold distS
  by_cases ht0 : 0 ≤ t
  · have : c % S ≤ |c % S + S * t| := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith [hS, ht0]
    exact le_trans (min_le_left _ _) this
  · have ht1 : t ≤ -1 := by omega
    have hneg : c % S + S * t ≤ c % S - S := by nlinarith [hS, ht1]
    have : S - c % S ≤ |c % S + S * t| := by
      rw [abs_of_nonpos (by omega)]
      omega
    exact le_trans (min_le_right _ _) this

/-- Straight contact bound from affine equation and offset bounds:
`3^o (A - 2^d A') = 2^d c' - c`, `0 ≤ c`, `4c ≤ 3^o 2^i`,
`0 ≤ c'`, `4c' ≤ 3^o 2^(i-d)` gives `|A - 2^d A'| ≤ 2^(i-1)`
(stated multiplied out to avoid nat subtraction). -/
theorem straight_contact_bound {o d i : ℕ} {A A' c c' : ℤ}
    (hdi : d ≤ i)
    (heq : (3 : ℤ) ^ o * (A - 2 ^ d * A') = 2 ^ d * c' - c)
    (hc0 : 0 ≤ c) (hc : 4 * c ≤ 3 ^ o * 2 ^ i)
    (hc'0 : 0 ≤ c') (hc' : 4 * c' ≤ 3 ^ o * 2 ^ (i - d)) :
    2 * |A - 2 ^ d * A'| ≤ 2 ^ i := by
  have hpow : (2 : ℤ) ^ d * 2 ^ (i - d) = 2 ^ i := by
    rw [← pow_add, Nat.add_sub_cancel' hdi]
  have hc'2 : 4 * (2 ^ d * c') ≤ 3 ^ o * 2 ^ i := by
    have hmul := mul_le_mul_of_nonneg_left hc'
      (pow_nonneg (show (0 : ℤ) ≤ 2 by norm_num) d)
    have hpow2 : (3 : ℤ) ^ o * (2 ^ d * 2 ^ (i - d)) = 3 ^ o * 2 ^ i := by
      rw [hpow]
    nlinarith [hmul, hpow2]
  have h1 : 4 * |(3 : ℤ) ^ o * (A - 2 ^ d * A')| ≤ 3 ^ o * 2 ^ i := by
    rw [heq, ← abs_of_pos (show (0 : ℤ) < 4 by norm_num), ← abs_mul, abs_le]
    constructor <;> nlinarith [hc, hc'2, hc0, hc'0,
      pow_pos (show (0 : ℤ) < 2 by norm_num) d]
  have h2 : |(3 : ℤ) ^ o * (A - 2 ^ d * A')|
      = 3 ^ o * |A - 2 ^ d * A'| := by
    rw [abs_mul, abs_of_pos (pow_pos (by norm_num) o)]
  rw [h2] at h1
  have h3 : (0 : ℤ) < 3 ^ o := pow_pos (by norm_num) o
  have h4 : (3 : ℤ) ^ o * (2 * |A - 2 ^ d * A'|) ≤ 3 ^ o * 2 ^ i := by
    nlinarith [h1]
  exact le_of_mul_le_mul_left h4 h3

/-- Crossed contact bound: `3^o (9A - 2^d A') = 2^d c' - c` with
`4c ≤ 9 * 3^o 2^i`, `4c' ≤ 3^o 2^(i-d)` gives
`2|9A - 2^d A'| ≤ 5 * 2^i`. -/
theorem crossed_contact_bound {o d i : ℕ} {A A' c c' : ℤ}
    (hdi : d ≤ i)
    (heq : (3 : ℤ) ^ o * (9 * A - 2 ^ d * A') = 2 ^ d * c' - c)
    (hc0 : 0 ≤ c) (hc : 4 * c ≤ 9 * 3 ^ o * 2 ^ i)
    (hc'0 : 0 ≤ c') (hc' : 4 * c' ≤ 3 ^ o * 2 ^ (i - d)) :
    2 * |9 * A - 2 ^ d * A'| ≤ 5 * 2 ^ i := by
  have hpow : (2 : ℤ) ^ d * 2 ^ (i - d) = 2 ^ i := by
    rw [← pow_add, Nat.add_sub_cancel' hdi]
  have hc'2 : 4 * (2 ^ d * c') ≤ 3 ^ o * 2 ^ i := by
    have hmul := mul_le_mul_of_nonneg_left hc'
      (pow_nonneg (show (0 : ℤ) ≤ 2 by norm_num) d)
    have hpow2 : (3 : ℤ) ^ o * (2 ^ d * 2 ^ (i - d)) = 3 ^ o * 2 ^ i := by
      rw [hpow]
    nlinarith [hmul, hpow2]
  have h1 : 2 * |(3 : ℤ) ^ o * (9 * A - 2 ^ d * A')| ≤ 5 * 3 ^ o * 2 ^ i := by
    have habs : 2 * |(3 : ℤ) ^ o * (9 * A - 2 ^ d * A')|
        = |2 * (3 : ℤ) ^ o * (9 * A - 2 ^ d * A')| := by
      rw [abs_mul]
      norm_num
      ring
    rw [habs, show 2 * (3 : ℤ) ^ o * (9 * A - 2 ^ d * A')
        = 2 * (2 ^ d * c' - c) by rw [← heq]; ring, abs_le]
    constructor <;> nlinarith [hc, hc'2, hc0, hc'0,
      pow_pos (show (0 : ℤ) < 2 by norm_num) d]
  have h2 : |(3 : ℤ) ^ o * (9 * A - 2 ^ d * A')|
      = 3 ^ o * |9 * A - 2 ^ d * A'| := by
    rw [abs_mul, abs_of_pos (pow_pos (by norm_num) o)]
  rw [h2] at h1
  have h3 : (0 : ℤ) < 3 ^ o := pow_pos (by norm_num) o
  have h4 : (3 : ℤ) ^ o * (2 * |9 * A - 2 ^ d * A'|)
      ≤ 3 ^ o * (5 * 2 ^ i) := by
    nlinarith [h1]
  exact le_of_mul_le_mul_left h4 h3

/-- Exact distance minima for `1 ≤ d ≤ 18`: straight max-arm distance
exceeds `2^52`, crossed exceeds `5 * 2^49`. -/
theorem dist_check : ∀ d : ℕ, 1 ≤ d → d ≤ 18 →
    2 ^ 52 < max (distS (B0 * (1 - 2 ^ d)))
        (distS (9 * B0 * (1 - 2 ^ d) + (2 ^ d - 1)))
    ∧ 5 * 2 ^ 49 < max (distS (9 * B0 * (1 - 2 ^ d) + 2 ^ d))
        (distS ((9 - 9 * 2 ^ d) * B0 - 1)) := by
  decide +kernel

/-- Width bound, straight orientation.  Arm contact inequalities in the
multiplied form `2|diff| ≤ 2^i`, clocks `iL iU ≤ D + 32`, `d ≤ D`,
centres `x y : ℤ`.  Then `19 ≤ D`. -/
theorem width_straight {x y : ℤ} {d D iL iU : ℕ}
    (hd : 1 ≤ d) (hdD : d ≤ D) (hiL : iL ≤ D + 32) (hiU : iU ≤ D + 32)
    (hL : 2 * |(B0 + S * x) - 2 ^ d * (B0 + S * y)| ≤ 2 ^ iL)
    (hU : 2 * |(9 * (B0 + S * x) - 1) - 2 ^ d * (9 * (B0 + S * y) - 1)|
      ≤ 2 ^ iU) :
    19 ≤ D := by
  by_contra hD
  push_neg at hD
  have hd18 : d ≤ 18 := by omega
  obtain ⟨hcheck, -⟩ := dist_check d hd hd18
  have hLL : distS (B0 * (1 - 2 ^ d)) ≤ 2 ^ 49 := by
    have h1 : distS (B0 * (1 - 2 ^ d))
        ≤ |(B0 + S * x) - 2 ^ d * (B0 + S * y)| := by
      have heq : (B0 + S * x) - 2 ^ d * (B0 + S * y)
          = B0 * (1 - 2 ^ d) + S * (x - 2 ^ d * y) := by ring
      rw [heq]
      exact distS_le _ _
    have h2 : (2 : ℤ) ^ iL ≤ 2 ^ 50 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [h1, hL, h2, abs_nonneg ((B0 + S * x) - 2 ^ d * (B0 + S * y))]
  have hUU : distS (9 * B0 * (1 - 2 ^ d) + (2 ^ d - 1)) ≤ 2 ^ 49 := by
    have h1 : distS (9 * B0 * (1 - 2 ^ d) + (2 ^ d - 1))
        ≤ |(9 * (B0 + S * x) - 1) - 2 ^ d * (9 * (B0 + S * y) - 1)| := by
      have heq : (9 * (B0 + S * x) - 1) - 2 ^ d * (9 * (B0 + S * y) - 1)
          = (9 * B0 * (1 - 2 ^ d) + (2 ^ d - 1)) + S * (9 * x - 9 * 2 ^ d * y) := by
        ring
      rw [heq]
      exact distS_le _ _
    have h2 : (2 : ℤ) ^ iU ≤ 2 ^ 50 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [h1, hU, h2,
      abs_nonneg ((9 * (B0 + S * x) - 1) - 2 ^ d * (9 * (B0 + S * y) - 1))]
  have : max (distS (B0 * (1 - 2 ^ d)))
      (distS (9 * B0 * (1 - 2 ^ d) + (2 ^ d - 1))) ≤ 2 ^ 49 :=
    max_le hLL hUU
  nlinarith [hcheck, this]

/-- Width bound, crossed orientation (LU and UL arms), contact
inequalities `2|diff| ≤ 5 * 2^i`.  Then `19 ≤ D`. -/
theorem width_crossed {x y : ℤ} {d D iLU iUL : ℕ}
    (hd : 1 ≤ d) (hdD : d ≤ D) (hiLU : iLU ≤ D + 32) (hiUL : iUL ≤ D + 32)
    (hLU : 2 * |9 * (B0 + S * x) - 2 ^ d * (9 * (B0 + S * y) - 1)|
      ≤ 5 * 2 ^ iLU)
    (hUL : 2 * |(9 * (B0 + S * x) - 1) - 9 * 2 ^ d * (B0 + S * y)|
      ≤ 5 * 2 ^ iUL) :
    19 ≤ D := by
  by_contra hD
  push_neg at hD
  have hd18 : d ≤ 18 := by omega
  obtain ⟨-, hcheck⟩ := dist_check d hd hd18
  have h1 : distS (9 * B0 * (1 - 2 ^ d) + 2 ^ d) ≤ 5 * 2 ^ 49 := by
    have hdist : distS (9 * B0 * (1 - 2 ^ d) + 2 ^ d)
        ≤ |9 * (B0 + S * x) - 2 ^ d * (9 * (B0 + S * y) - 1)| := by
      have heq : 9 * (B0 + S * x) - 2 ^ d * (9 * (B0 + S * y) - 1)
          = (9 * B0 * (1 - 2 ^ d) + 2 ^ d) + S * (9 * x - 9 * 2 ^ d * y) := by
        ring
      rw [heq]
      exact distS_le _ _
    have h2 : (2 : ℤ) ^ iLU ≤ 2 ^ 50 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [hdist, hLU, h2,
      abs_nonneg (9 * (B0 + S * x) - 2 ^ d * (9 * (B0 + S * y) - 1))]
  have h2 : distS ((9 - 9 * 2 ^ d) * B0 - 1) ≤ 5 * 2 ^ 49 := by
    have hdist : distS ((9 - 9 * 2 ^ d) * B0 - 1)
        ≤ |(9 * (B0 + S * x) - 1) - 9 * 2 ^ d * (B0 + S * y)| := by
      have heq : (9 * (B0 + S * x) - 1) - 9 * 2 ^ d * (B0 + S * y)
          = ((9 - 9 * 2 ^ d) * B0 - 1) + S * (9 * x - 9 * 2 ^ d * y) := by
        ring
      rw [heq]
      exact distS_le _ _
    have h3 : (2 : ℤ) ^ iUL ≤ 2 ^ 50 :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [hdist, hUL, h3,
      abs_nonneg ((9 * (B0 + S * x) - 1) - 9 * 2 ^ d * (B0 + S * y))]
  have hmax : max (distS (9 * B0 * (1 - 2 ^ d) + 2 ^ d))
      (distS ((9 - 9 * 2 ^ d) * B0 - 1)) ≤ 5 * 2 ^ 49 :=
    max_le h1 h2
  nlinarith [hcheck, hmax]

end CollatzConjecture.Depth15PacketWidth
