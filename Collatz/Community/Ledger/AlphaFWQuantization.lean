import Mathlib

/-!
# Alpha_f W-monotonicity and strict ceil quantization

Abstract lemmas for the compact BFSX frame audit (thinking-k run24,
note `n-fe022ab1c0`, part `lean-2b099cfa3a02`).  No census data and no
Collatz definitions: the six child formulas enter through exact
cleared-division hypotheses, so exactness of the divisions in the
consumer's `children()` is an explicit input, not asserted here.

For `W V D Q = V * 3^Q / 2^(D+Q)`, each child formula has the shape
`V' * 3^q = (2^d * V - b) * 2^q` with `b > 0`:
`V % 3 = 2`: `(d, b) = (1, 1), (2, 2), (3, 7), (4, 10)`;
`V % 3 = 1`: `(d, b) = (2, 2), (4, 10)`.
Hence the cleared bound `V' * 3^q ≤ V * 2^(d+q)` and
`W V' (D+d) (Q+q) ≤ W V D Q`.  The residue hypotheses are recorded in
the six corollaries but are not needed for the inequality.

Also: strict integer quantization `q(C) = ⌈C / u⌉` (`u > 0`) satisfies
`C ≤ q(C) * u` and `q(Cnew) < q(Cdom) → Cnew < Cdom`, with no epsilon;
and the exact C-term identity
`γ * 2^(-(D - L*Q)) = γ * 3^Q / 2^(D+Q)` for `L = log₂ 3 - 1`.
-/

namespace AlphaFWQuantization

/-- The frame weight `W = V * 3^Q / 2^(D+Q)`, as a rational. -/
def W (V D Q : ℕ) : ℚ := (V : ℚ) * 3 ^ Q / 2 ^ (D + Q)

/-- Cleared child bound: an exact child formula
`V' * 3^q = (2^d * V - b) * 2^q` with `b > 0` gives
`V' * 3^q ≤ V * 2^(d+q)`.  This is the exact cleared form of
`W V' (D+d) (Q+q) ≤ W V D Q`. -/
theorem cleared_le_of_child {V V' d q b : ℕ} (_hb : 0 < b)
    (h : V' * 3 ^ q = (2 ^ d * V - b) * 2 ^ q) :
    V' * 3 ^ q ≤ V * 2 ^ (d + q) := by
  rw [h, pow_add]
  have hle : 2 ^ d * V - b ≤ 2 ^ d * V := Nat.sub_le _ _
  calc (2 ^ d * V - b) * 2 ^ q ≤ (2 ^ d * V) * 2 ^ q :=
        Nat.mul_le_mul_right _ hle
    _ = V * (2 ^ d * 2 ^ q) := by ring

/-- `W` is nonincreasing along any step satisfying the cleared bound. -/
theorem W_le_of_cleared {V V' D Q d q : ℕ}
    (h : V' * 3 ^ q ≤ V * 2 ^ (d + q)) :
    W V' (D + d) (Q + q) ≤ W V D Q := by
  have hc : (V' : ℚ) * 3 ^ q ≤ (V : ℚ) * 2 ^ (d + q) := by
    exact_mod_cast h
  have hmul := mul_le_mul_of_nonneg_right hc
    (show (0 : ℚ) ≤ 3 ^ Q * 2 ^ (D + Q) by positivity)
  unfold W
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ (D + d + (Q + q))),
    div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℚ) < 2 ^ (D + Q))]
  rw [pow_add (3 : ℚ) Q q,
    show D + d + (Q + q) = (D + Q) + (d + q) by ring,
    pow_add (2 : ℚ) (D + Q) (d + q)]
  linear_combination hmul

/-- `W` is nonincreasing along any exact child formula as above. -/
theorem W_le_of_child {V V' D Q d q b : ℕ} (hb : 0 < b)
    (h : V' * 3 ^ q = (2 ^ d * V - b) * 2 ^ q) :
    W V' (D + d) (Q + q) ≤ W V D Q :=
  W_le_of_cleared (cleared_le_of_child hb h)

/-- Child case `V % 3 = 2`, `d = 1`: `V' * 3^q = (2V - 1) * 2^q`. -/
theorem W_le_child_mod2_d1 {V V' D Q q : ℕ} (_hV : V % 3 = 2)
    (h : V' * 3 ^ q = (2 * V - 1) * 2 ^ q) :
    W V' (D + 1) (Q + q) ≤ W V D Q :=
  W_le_of_child (d := 1) (b := 1) (by norm_num) (by simpa using h)

/-- Child case `V % 3 = 2`, `d = 2`: `V' * 3^q = (4V - 2) * 2^q`. -/
theorem W_le_child_mod2_d2 {V V' D Q q : ℕ} (_hV : V % 3 = 2)
    (h : V' * 3 ^ q = (4 * V - 2) * 2 ^ q) :
    W V' (D + 2) (Q + q) ≤ W V D Q :=
  W_le_of_child (d := 2) (b := 2) (by norm_num) (by simpa using h)

/-- Child case `V % 3 = 2`, `d = 3`: `V' * 3^q = (8V - 7) * 2^q`. -/
theorem W_le_child_mod2_d3 {V V' D Q q : ℕ} (_hV : V % 3 = 2)
    (h : V' * 3 ^ q = (8 * V - 7) * 2 ^ q) :
    W V' (D + 3) (Q + q) ≤ W V D Q :=
  W_le_of_child (d := 3) (b := 7) (by norm_num) (by simpa using h)

/-- Child case `V % 3 = 2`, `d = 4`, `q = 0`: `V' = 16V - 10`. -/
theorem W_le_child_mod2_d4 {V V' D Q : ℕ} (_hV : V % 3 = 2)
    (h : V' = 16 * V - 10) :
    W V' (D + 4) Q ≤ W V D Q := by
  have h' : V' * 3 ^ 0 = (2 ^ 4 * V - 10) * 2 ^ 0 := by
    simp [h]
  simpa using W_le_of_child (V := V) (V' := V') (D := D) (Q := Q)
    (d := 4) (q := 0) (b := 10) (by norm_num) h'

/-- Child case `V % 3 = 1`, `d = 2`, `q = 0`: `V' = 4V - 2`. -/
theorem W_le_child_mod1_d2 {V V' D Q : ℕ} (_hV : V % 3 = 1)
    (h : V' = 4 * V - 2) :
    W V' (D + 2) Q ≤ W V D Q := by
  have h' : V' * 3 ^ 0 = (2 ^ 2 * V - 2) * 2 ^ 0 := by
    simp [h]
  simpa using W_le_of_child (V := V) (V' := V') (D := D) (Q := Q)
    (d := 2) (q := 0) (b := 2) (by norm_num) h'

/-- Child case `V % 3 = 1`, `d = 4`: `V' * 3^q = (16V - 10) * 2^q`. -/
theorem W_le_child_mod1_d4 {V V' D Q q : ℕ} (_hV : V % 3 = 1)
    (h : V' * 3 ^ q = (16 * V - 10) * 2 ^ q) :
    W V' (D + 4) (Q + q) ≤ W V D Q :=
  W_le_of_child (d := 4) (b := 10) (by norm_num) (by simpa using h)

/-- Integer path corollary: if `W V D Q ≤ V₀` (as happens along any
path from the initial state `D = Q = 0`, `W = V₀`, by iterating
`W_le_of_child`), then `V * 3^Q ≤ V₀ * 2^(D+Q)`. -/
theorem cleared_le_of_W_le {V V₀ D Q : ℕ} (h : W V D Q ≤ (V₀ : ℚ)) :
    V * 3 ^ Q ≤ V₀ * 2 ^ (D + Q) := by
  unfold W at h
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < 2 ^ (D + Q))] at h
  have h' : (V : ℚ) * 3 ^ Q ≤ (V₀ : ℚ) * 2 ^ (D + Q) := by
    linarith [h]
  exact_mod_cast h'

/-- Quantization upper bound: `C ≤ ⌈C / u⌉ * u` for `u > 0`. -/
theorem le_ceil_div_mul {C u : ℚ} (hu : 0 < u) :
    C ≤ (⌈C / u⌉ : ℚ) * u := by
  have h := Int.le_ceil (C / u)
  have hmul := mul_le_mul_of_nonneg_right h hu.le
  rwa [div_mul_cancel₀ C hu.ne'] at hmul

/-- Strict quantization dominance, no epsilon: if
`⌈Cnew / u⌉ < ⌈Cdom / u⌉` with `u > 0`, then `Cnew < Cdom`. -/
theorem lt_of_ceil_div_lt {Cnew Cdom u : ℚ} (hu : 0 < u)
    (h : ⌈Cnew / u⌉ < ⌈Cdom / u⌉) :
    Cnew < Cdom := by
  have h1 : Cnew ≤ (⌈Cnew / u⌉ : ℚ) * u := le_ceil_div_mul hu
  have h2 : (⌈Cnew / u⌉ : ℚ) ≤ (⌈Cdom / u⌉ : ℚ) - 1 := by
    have : ⌈Cnew / u⌉ + 1 ≤ ⌈Cdom / u⌉ := h
    exact_mod_cast (by omega : ⌈Cnew / u⌉ ≤ ⌈Cdom / u⌉ - 1)
  have h3 : ((⌈Cdom / u⌉ : ℚ) - 1) * u < Cdom := by
    have hceil : (⌈Cdom / u⌉ : ℚ) < Cdom / u + 1 := Int.ceil_lt_add_one _
    have hmul := mul_lt_mul_of_pos_right
      (show (⌈Cdom / u⌉ : ℚ) - 1 < Cdom / u by linarith) hu
    rwa [div_mul_cancel₀ Cdom hu.ne'] at hmul
  calc Cnew ≤ (⌈Cnew / u⌉ : ℚ) * u := h1
    _ ≤ ((⌈Cdom / u⌉ : ℚ) - 1) * u :=
        mul_le_mul_of_nonneg_right h2 hu.le
    _ < Cdom := h3

/-- Exact C-term identity: for `L = log₂ 3 - 1`,
`γ * 2^(-(D - L*Q)) = γ * 3^Q / 2^(D+Q)` over the reals. -/
theorem c_term_identity (γ : ℝ) (D Q : ℕ) :
    γ * (2 : ℝ) ^ (-((D : ℝ) - (Real.logb 2 3 - 1) * Q))
      = γ * 3 ^ Q / 2 ^ (D + Q) := by
  have h2L : (2 : ℝ) ^ (Real.logb 2 3 - 1) = 3 / 2 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
      Real.rpow_one]
  have hpow : (2 : ℝ) ^ ((Real.logb 2 3 - 1) * Q) = 3 ^ Q / 2 ^ Q := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), h2L,
      Real.rpow_natCast, div_pow]
  rw [show -((D : ℝ) - (Real.logb 2 3 - 1) * Q)
        = (Real.logb 2 3 - 1) * Q - D by ring,
    Real.rpow_sub (by norm_num : (0 : ℝ) < 2), hpow,
    Real.rpow_natCast, pow_add]
  field_simp

end AlphaFWQuantization
