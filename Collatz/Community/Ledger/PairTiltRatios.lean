import Mathlib

/-!
# Pair-tilt U exact one-step ratios + corrected block factor
(delegate lean-4059ca46ee82)

Source: n-f66dee878e sec. 1 (exact one-step ratios for the pair-tilt
potential `U` in the `L_I` tail frontier) and coordinator audit
n-7c0166cd8b secs. 2 and 5 (ratios verified; the n-c9a8761216 sec. 4
conditional block numbers invalid through double-counted `v >= 5`
mass, corrected factor stated there).

Setting, stated explicitly (nothing weakened): real `p` with
`1/2 < p < 1` (in the application `p = log_3 2`, but only the range
is used), `lam = log (p / (1 - p))`, `q = 2 * sqrt (p * (1 - p))`.

Proved in full, as real-number identities (no probability API):

(1) `q_mul_exp_half`: `q * exp (lam / 2) = 2 * p`, and
    `q_mul_exp_neg_half`: `q * exp (-lam / 2) = 2 * (1 - p)`.
    Hence `(q/2) * exp (lam/2) = p` and `(q/2) * exp (-lam/2) = 1-p`
    (`half_q_mul_exp_half`, `half_q_mul_exp_neg_half`).
(2) `ratio_pos`: for integer `g >= 1` and real `m != 0`,
    `(q/2) * ((m+1-p) * exp (lam/2) + (m-p) * exp (-lam/2)) / m = 1`
    (differ node, `g >= 1`: no decay).
(3) `ratio_neg`: for integer `g <= -1` and real `m != 0`,
    `(q/2) * ((m+1-p) * exp (-lam/2) + (m-p) * exp (lam/2)) / m
      = 1 - (2*p - 1) / m` (differ node, `g <= -1`: `O(1/m)` decay).
(4) `ratio_zero_eq` / `ratio_zero_lt`: for `m > 0`,
    `(q/2) * ((m+1-p) + (m-p)) * exp (-lam/2) / m
      = (1-p) * (2*m + 1 - 2*p) / m < 2 * (1-p)`
    (differ node, `g = 0`: the strong decay channel).
(5) `block_factor_mono`: shrinking guaranteed-decay shares weakens
    the conditional block bound: if `0 <= a' <= a`, `0 <= b' <= b`
    and `M >= 1`, then
    `1 - a*(2p-1) - b*(2p-1)/M <= 1 - a'*(2p-1) - b'*(2p-1)/M`.
    This is the direction of the n-c9a8761216 sec. 4 error: the full
    `g = 0` share cannot be spent as guaranteed decay while the same
    `v >= 5` allowance is also spent on the `g <= -1` share.
    `corrected_block_factor_le` instantiates this with the corrected
    share lower bounds of n-7c0166cd8b sec. 5 as explicit hypotheses
    (`8521/1000000 <= a`, `700019/1000000 <= b`); the rounded shares
    themselves are NOT asserted exact or proved here.

Not claimed: the frontier shares, any frontier-averaged `rho`, a
useful `L_I` tail bound, `B*(16) = 149513`, S cover / StepOnS,
pointwise `Q(B)`, callbacks, ChartAsk.  This pins only the exact
ratio algebra and the corrected conditional factor form.
-/

namespace CollatzConjecture.PairTiltRatios

/-- The tilt parameter `lam = log (p / (1 - p))`. -/
noncomputable def tiltLam (p : ℝ) : ℝ := Real.log (p / (1 - p))

/-- The tilt factor `q = 2 * sqrt (p * (1 - p))`. -/
noncomputable def tiltQ (p : ℝ) : ℝ := 2 * Real.sqrt (p * (1 - p))

/-- Equality from equality of squares for nonnegative quantities. -/
theorem eq_of_sq_eq_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  have hprod : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hprod with h1 | h1
  · linarith
  · -- a + b = 0 with a, b >= 0 forces a = b = 0
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    rw [ha0, hb0]

/-- (1a) `q * exp (lam / 2) = 2 * p` for `1/2 < p < 1`. -/
theorem q_mul_exp_half {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    tiltQ p * Real.exp (tiltLam p / 2) = 2 * p := by
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hEsq : Real.exp (tiltLam p / 2) ^ 2 = p / (1 - p) := by
    have h : Real.exp (tiltLam p / 2) ^ 2 = Real.exp (tiltLam p) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [h]
    unfold tiltLam
    exact Real.exp_log (by positivity)
  have hsq : (tiltQ p * Real.exp (tiltLam p / 2)) ^ 2 = (2 * p) ^ 2 := by
    rw [mul_pow, hEsq]
    unfold tiltQ
    rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ p * (1 - p))]
    field_simp
  apply eq_of_sq_eq_sq_of_nonneg _ _ hsq
  · apply mul_nonneg _ (le_of_lt (Real.exp_pos _))
    unfold tiltQ
    positivity
  · linarith

/-- (1b) `q * exp (-lam / 2) = 2 * (1 - p)` for `1/2 < p < 1`. -/
theorem q_mul_exp_neg_half {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    tiltQ p * Real.exp (-tiltLam p / 2) = 2 * (1 - p) := by
  have hp0 : 0 < p := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hEsq : Real.exp (-tiltLam p / 2) ^ 2 = (1 - p) / p := by
    have h : Real.exp (-tiltLam p / 2) ^ 2 = Real.exp (-tiltLam p) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [h]
    unfold tiltLam
    rw [Real.exp_neg, Real.exp_log (by positivity : (0:ℝ) < p / (1 - p)),
      inv_div]
  have hsq : (tiltQ p * Real.exp (-tiltLam p / 2)) ^ 2
      = (2 * (1 - p)) ^ 2 := by
    rw [mul_pow, hEsq]
    unfold tiltQ
    rw [mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ p * (1 - p))]
    field_simp
  apply eq_of_sq_eq_sq_of_nonneg _ _ hsq
  · apply mul_nonneg _ (le_of_lt (Real.exp_pos _))
    unfold tiltQ
    positivity
  · linarith

/-- `(q/2) * exp (lam/2) = p`. -/
theorem half_q_mul_exp_half {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    tiltQ p / 2 * Real.exp (tiltLam p / 2) = p := by
  rw [div_mul_eq_mul_div, q_mul_exp_half hp1 hp2]
  ring

/-- `(q/2) * exp (-lam/2) = 1 - p`. -/
theorem half_q_mul_exp_neg_half {p : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1) :
    tiltQ p / 2 * Real.exp (-tiltLam p / 2) = 1 - p := by
  rw [div_mul_eq_mul_div, q_mul_exp_neg_half hp1 hp2]
  ring

/-- (2) Differ-node ratio at `g >= 1` is exactly `1`, for every
`m != 0`: no decay in this regime. -/
theorem ratio_pos {p m : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1)
    (g : ℤ) (_hg : 1 ≤ g) (hm : m ≠ 0) :
    tiltQ p / 2 * ((m + 1 - p) * Real.exp (tiltLam p / 2)
      + (m - p) * Real.exp (-tiltLam p / 2)) / m = 1 := by
  have hA := half_q_mul_exp_half hp1 hp2
  have hB := half_q_mul_exp_neg_half hp1 hp2
  rw [div_eq_iff hm]
  linear_combination (m + 1 - p) * hA + (m - p) * hB

/-- (3) Differ-node ratio at `g <= -1` is exactly
`1 - (2*p - 1) / m`, for every `m != 0`: `O(1/m)` decay. -/
theorem ratio_neg {p m : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1)
    (g : ℤ) (_hg : g ≤ -1) (hm : m ≠ 0) :
    tiltQ p / 2 * ((m + 1 - p) * Real.exp (-tiltLam p / 2)
      + (m - p) * Real.exp (tiltLam p / 2)) / m
      = 1 - (2 * p - 1) / m := by
  have hA := half_q_mul_exp_half hp1 hp2
  have hB := half_q_mul_exp_neg_half hp1 hp2
  have key : tiltQ p / 2 * ((m + 1 - p) * Real.exp (-tiltLam p / 2)
      + (m - p) * Real.exp (tiltLam p / 2)) = m - (2 * p - 1) := by
    linear_combination (m + 1 - p) * hB + (m - p) * hA
  rw [key]
  field_simp

/-- (4a) Differ-node ratio at `g = 0` is exactly
`(1-p) * (2*m + 1 - 2*p) / m`. -/
theorem ratio_zero_eq {p m : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1)
    (_hm : 0 < m) :
    tiltQ p / 2 * ((m + 1 - p) + (m - p)) * Real.exp (-tiltLam p / 2) / m
      = (1 - p) * (2 * m + 1 - 2 * p) / m := by
  have hB := half_q_mul_exp_neg_half hp1 hp2
  have key : tiltQ p / 2 * ((m + 1 - p) + (m - p))
      * Real.exp (-tiltLam p / 2) = (1 - p) * (2 * m + 1 - 2 * p) := by
    linear_combination (2 * m + 1 - 2 * p) * hB
  rw [key]

/-- (4b) The `g = 0` ratio is `< 2 * (1 - p)` for `m > 0`: the strong
decay channel (in the application `2*(1-p) = 0.738140492857...`). -/
theorem ratio_zero_lt {p m : ℝ} (hp1 : 1 / 2 < p) (hp2 : p < 1)
    (hm : 0 < m) :
    tiltQ p / 2 * ((m + 1 - p) + (m - p)) * Real.exp (-tiltLam p / 2) / m
      < 2 * (1 - p) := by
  rw [ratio_zero_eq hp1 hp2 hm]
  have h1 : (2 * m + 1 - 2 * p) / m < 2 := by
    rw [div_lt_iff₀ hm]
    linarith
  calc (1 - p) * (2 * m + 1 - 2 * p) / m
      = (1 - p) * ((2 * m + 1 - 2 * p) / m) := by ring
    _ < (1 - p) * 2 :=
        mul_lt_mul_of_pos_left h1 (by linarith)
    _ = 2 * (1 - p) := by ring

/-- (5) Corrected conditional block arithmetic, general form:
shrinking the guaranteed-decay shares `a, b` to `a' <= a`, `b' <= b`
weakens (raises) the block bound `1 - a*(2p-1) - b*(2p-1)/M`.
Spending a share that is not actually guaranteed therefore
understates the bound, which is the n-c9a8761216 sec. 4 error
direction identified in n-7c0166cd8b sec. 5.  No rounded share is
hardcoded as exact here. -/
theorem block_factor_mono {p a a' b b' M : ℝ} (hp : 1 / 2 < p)
    (ha' : 0 ≤ a') (haa : a' ≤ a) (ha : 0 ≤ a)
    (hb' : 0 ≤ b') (hbb : b' ≤ b) (hb : 0 ≤ b)
    (hM : 1 ≤ M) :
    1 - a * (2 * p - 1) - b * (2 * p - 1) / M
      ≤ 1 - a' * (2 * p - 1) - b' * (2 * p - 1) / M := by
  have hd : 0 ≤ 2 * p - 1 := by linarith
  have hMpos : 0 < M := by linarith
  have h1 : a' * (2 * p - 1) ≤ a * (2 * p - 1) :=
    mul_le_mul_of_nonneg_right haa hd
  have h2 : b' * (2 * p - 1) / M ≤ b * (2 * p - 1) / M := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbb hd) (inv_nonneg.mpr hMpos.le)
  linarith

/-- The corrected conditional block factor of n-7c0166cd8b sec. 5,
with the corrected guaranteed-share lower bounds
(`a >= 0.008521` good `g = 0` share, `b >= 0.700019` good
`g <= -1` share) as explicit hypotheses.  The shares themselves are
frontier data, not proved here; only the factor arithmetic is. -/
theorem corrected_block_factor_le {p a b M : ℝ} (hp : 1 / 2 < p)
    (hM : 1 ≤ M) (ha : 8521 / 1000000 ≤ a) (hb : 700019 / 1000000 ≤ b) :
    1 - a * (2 * p - 1) - b * (2 * p - 1) / M
      ≤ 1 - (8521 / 1000000) * (2 * p - 1)
        - (700019 / 1000000) * (2 * p - 1) / M :=
  block_factor_mono hp (by norm_num) ha (by linarith [ha])
    (by norm_num) hb (by linarith [hb]) hM

#print axioms q_mul_exp_half
#print axioms q_mul_exp_neg_half
#print axioms ratio_pos
#print axioms ratio_neg
#print axioms ratio_zero_eq
#print axioms ratio_zero_lt
#print axioms block_factor_mono
#print axioms corrected_block_factor_le

end CollatzConjecture.PairTiltRatios
