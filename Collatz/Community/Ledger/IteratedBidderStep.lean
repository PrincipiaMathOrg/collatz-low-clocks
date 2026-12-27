import Mathlib

/-! Abstract stage step for the iterated bidder bound
(delegate lean-ffd8bde2ae38, paper n-fac99a3810).
This file is the identification-free arithmetic core only:
one bid stage with multiplier M, Allowed factor F, previous
cost lower bound C t >= c * t^d, stay bid M * C x and offer
bid M * C v - 1 with v >= x / F.  The raw bound
M * c * (x / F)^d >= 2 absorbs the -1 by halving, giving
key >= (M * c * (x / F)^d) / 2 and cost >= key^2.
Instantiating M, F, c, d at the five landed stages
(Half/Quarter/Eighth/Sixteenth/ThirtySecond) and identifying
key/cost with the landed PowerDirectBid/PowerRayPrice
definitions is the remaining bridge; nothing about those
definitions, price, or Below is asserted here. -/

namespace IteratedBidderStep

theorem half_le_sub_one {K : ℝ} (hK : 2 ≤ K) : K / 2 ≤ K - 1 := by
  linarith

/-- One-stage key lower bound.  `hkey` says the key is one of
the two bids (stay or offer); both bids dominate the halved
raw bound, the offer via the -1 absorption. -/
theorem key_lower {M F c x v key : ℝ} {d : ℕ} {C : ℝ → ℝ}
    (hM : 0 < M) (hF : 1 ≤ F) (hc : 0 < c) (hx : 0 < x)
    (hv : x / F ≤ v)
    (hCx : c * x ^ d ≤ C x) (hCv : c * v ^ d ≤ C v)
    (hraw : 2 ≤ M * c * (x / F) ^ d)
    (hkey : key = M * C x ∨ key = M * C v - 1) :
    (M * c * (x / F) ^ d) / 2 ≤ key := by
  have hFpos : 0 < F := lt_of_lt_of_le one_pos hF
  have hxF : 0 < x / F := div_pos hx hFpos
  have hpow_v : (x / F) ^ d ≤ v ^ d :=
    pow_le_pow_left₀ hxF.le hv d
  have hxF_le_x : x / F ≤ x := by
    rw [div_le_iff₀ hFpos]
    nlinarith [hx.le, hF]
  have hpow_x : (x / F) ^ d ≤ x ^ d :=
    pow_le_pow_left₀ hxF.le hxF_le_x d
  have hstay : (M * c * (x / F) ^ d) / 2 ≤ M * C x := by
    have h1 : M * c * (x / F) ^ d ≤ M * C x := by
      have h2 : c * (x / F) ^ d ≤ C x :=
        le_trans (mul_le_mul_of_nonneg_left hpow_x hc.le) hCx
      calc M * c * (x / F) ^ d = M * (c * (x / F) ^ d) := by ring
        _ ≤ M * C x := mul_le_mul_of_nonneg_left h2 hM.le
    linarith [h1, hraw]
  have hoffer : (M * c * (x / F) ^ d) / 2 ≤ M * C v - 1 := by
    have h1 : M * c * (x / F) ^ d ≤ M * C v := by
      have h2 : c * (x / F) ^ d ≤ C v :=
        le_trans (mul_le_mul_of_nonneg_left hpow_v hc.le) hCv
      calc M * c * (x / F) ^ d = M * (c * (x / F) ^ d) := by ring
        _ ≤ M * C v := mul_le_mul_of_nonneg_left h2 hM.le
    have h2 : (M * c * (x / F) ^ d) / 2
        ≤ (M * c * (x / F) ^ d) - 1 := half_le_sub_one hraw
    linarith [h1, h2]
  rcases hkey with rfl | rfl
  · exact hstay
  · exact hoffer

/-- Cost form: cost = key^2 + min(x, key) dominates the
square of the halved raw bound. -/
theorem cost_lower {M F c x v key cost : ℝ} {d : ℕ} {C : ℝ → ℝ}
    (hM : 0 < M) (hF : 1 ≤ F) (hc : 0 < c) (hx : 0 < x)
    (hv : x / F ≤ v)
    (hCx : c * x ^ d ≤ C x) (hCv : c * v ^ d ≤ C v)
    (hraw : 2 ≤ M * c * (x / F) ^ d)
    (hkey : key = M * C x ∨ key = M * C v - 1)
    (hcost : cost = key ^ 2 + min x key) :
    ((M * c * (x / F) ^ d) / 2) ^ 2 ≤ cost := by
  have hkl := key_lower hM hF hc hx hv hCx hCv hraw hkey
  have hnonneg : 0 ≤ (M * c * (x / F) ^ d) / 2 := by linarith [hraw]
  have hsq : ((M * c * (x / F) ^ d) / 2) ^ 2 ≤ key ^ 2 :=
    pow_le_pow_left₀ hnonneg hkl 2
  rw [hcost]
  have hmin : 0 ≤ min x key := by
    apply le_min hx.le
    linarith [hkl, hnonneg]
  linarith [hsq, hmin]

/-- Helper-upper stage step: with no offer, key = M * Cprev
and cost = key^2 + min(c0, key) <= key^2 + c0; a previous
upper bound Cprev < c * c0^d with 0 <= Cprev gives cost < (M*c)^2 * c0^(2d)
+ c0.  Exponent bookkeeping for the five stages is the
consumer's arithmetic on top of this. -/
theorem cost_upper {M c c0 key cost Cprev : ℝ} {d : ℕ}
    (hM : 0 < M) (hc : 0 < c) (hc0 : 0 ≤ c0)
    (hCprev : 0 ≤ Cprev)
    (hprev : Cprev < c * c0 ^ d)
    (hkey : key = M * Cprev)
    (hcost : cost = key ^ 2 + min c0 key) :
    cost < (M * c) ^ 2 * c0 ^ (2 * d) + c0 := by
  have hkey_lt : key < M * (c * c0 ^ d) := by
    rw [hkey]
    exact mul_lt_mul_of_pos_left hprev hM
  have hkey_nonneg : 0 ≤ key := by
    rw [hkey]
    exact mul_nonneg hM.le hCprev
  have hsq : key ^ 2 < (M * (c * c0 ^ d)) ^ 2 := by
    apply pow_lt_pow_left₀ hkey_lt hkey_nonneg (by norm_num : (2:ℕ) ≠ 0)
  have hrewrite : (M * (c * c0 ^ d)) ^ 2
      = (M * c) ^ 2 * c0 ^ (2 * d) := by
    rw [mul_pow M (c * c0 ^ d) 2, mul_pow c (c0 ^ d) 2,
      mul_pow M c 2, ← pow_mul c0 d 2, mul_comm d 2]
    ring
  rw [hcost]
  have hmin : min c0 key ≤ c0 := min_le_left _ _
  linarith [hsq, hmin, hrewrite.le]

#print axioms key_lower
#print axioms cost_lower
#print axioms cost_upper

end IteratedBidderStep
