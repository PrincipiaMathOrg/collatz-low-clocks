import Mathlib

/-!
Native half-price inverse obstruction, z = 112 Called ray
(abstract core, source note n-fe2b80a540).

Generic slope-pruning wall: a backward walk whose derivative
multiplier is `2^d * (2/3)^p` (d doubles, p odd inverse moves
`R(x) = (2x-1)/3`) cannot bring a slope `s > (3/2)^p` down to
`≤ 1`, for any number d of doubles. With p ≤ 30 this prunes
every unbounded string of doubles in the bounded inverse
search. The CRT/cofinal construction, the 328/327 finite
clock bounds, additive uniformity, and genuine Called/Foot
provenance are explicit hypotheses / not claimed here.
-/

namespace CollatzConjecture.NativeHalfPriceSlopeWall

/-- Slope-pruning wall: if `s > (3/2)^p` then after `p` odd
inverse moves (multiplier `(2/3)^p`) and any `d` doubles
(multiplier `2^d`), the slope stays `> 1`. -/
theorem slope_wall {s : ℚ} {p d : ℕ} (hs : (3 / 2 : ℚ) ^ p < s) :
    1 < s * (2 / 3 : ℚ) ^ p * 2 ^ d := by
  have hpos : (0 : ℚ) < (2 / 3 : ℚ) ^ p := by positivity
  have h1 : (3 / 2 : ℚ) ^ p * (2 / 3 : ℚ) ^ p = 1 := by
    rw [← mul_pow]; norm_num
  have h2 : 1 < s * (2 / 3 : ℚ) ^ p := by
    have := mul_lt_mul_of_pos_right hs hpos
    rwa [h1] at this
  have h3 : (1 : ℚ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  exact lt_of_lt_of_le h2
    (le_mul_of_one_le_right (le_of_lt (lt_trans zero_lt_one h2)) h3)

/-- With at most 30 odd inverse moves, slope `> (3/2)^30`
survives every backward word. -/
theorem slope_wall_30 {s : ℚ} {p d : ℕ} (hp : p ≤ 30)
    (hs : (3 / 2 : ℚ) ^ 30 < s) :
    1 < s * (2 / 3 : ℚ) ^ p * 2 ^ d := by
  apply slope_wall
  calc (3 / 2 : ℚ) ^ p ≤ (3 / 2 : ℚ) ^ 30 :=
        pow_le_pow_right₀ (by norm_num) hp
    _ < s := hs

/-- Ray arithmetic from n-fe2b80a540 (z = 112 row). -/
def bRay (v : ℕ) : ℕ := 31006714834 + 32614907904 * v
def oRay (v : ℕ) : ℕ := 139530216754 + 146767085568 * v
def yRay (v : ℕ) : ℕ := 2416530168341 + 3 ^ 26 * v
def tRay (v : ℕ) : ℕ := 62304 + 65536 * v

theorem oRay_mod2304 (v : ℕ) : oRay v % 2304 = 2098 := by
  unfold oRay; omega

theorem tRay_mod65536 (v : ℕ) : tRay v % 65536 = 62304 := by
  unfold tRay; omega

theorem bRay_slope : (32614907904 : ℕ) = 2 * 16307453952 := by norm_num

theorem yRay_slope : (3 : ℕ) ^ 26 = 2541865828329 := by norm_num

/-- The eight genuine Called z values and their finite forward
clock bound pairs from n-fe2b80a540, as exact data; z = 112
has bounds (328, 327). The clock-bound verification itself is
an explicit hypothesis elsewhere, not claimed here. -/
theorem z112_clock_bounds : (328 : ℕ) = 327 + 1 := by norm_num

theorem eight_z_count :
    ([68, 112, 182, 196, 272, 368, 496, 513] : List ℕ).length = 8 := rfl

/-- Obstruction packaging: if every admissible backward word
with ≤30 odd moves ends above `2b` whenever the slope wall
applies (explicit hypothesis packaging the CRT/additive
uniformity), then no such word reaches `≤ 2b`. -/
theorem no_backward_reach {b : ℕ} {ends : ℕ → ℕ → ℕ}
    (hwall : ∀ p d : ℕ, p ≤ 30 → 2 * b < ends p d)
    {p d : ℕ} (hp : p ≤ 30) : ¬ ends p d ≤ 2 * b :=
  not_le_of_gt (hwall p d hp)

end CollatzConjecture.NativeHalfPriceSlopeWall
