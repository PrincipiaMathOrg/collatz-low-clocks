import Mathlib
import Collatz.Community.Ledger.PsiPruning

/-!
# Optimal dyadic pruning potential (delegate lean-c325ddf29f73,
note n-106904a7f2 sec. 1)

Reuses the landed `PsiPruning` constants `kK = 1 / (2 log 3)` and
`cC = log (3/2) / (2 log 3)` (so `cC = kK * log (3/2)` and
`cC + kK * log 2 = 1/2`); no competing `D`/`Psi` definitions.

For `H > 0` and `n = dyadicN H = ⌊log₂ H⌋₊` (so `n = 0` for
`H < 2`, and `2^n ≤ H < 2^(n+1)` for `H ≥ 1`),

  `dyadicF H = kK * log (H / 2^n) + (2^n - 1) / H - n * cC`,
  `dyadicFplus H = max (dyadicF H) 0`.

At dyadic points the upper band is used; continuity there is the
identity `kK * log 2 + cC = 1/2`, reflected in
`dyadicF_two_pow : dyadicF (2^n) = 1 - 2^(-n) - n * cC` and in
`dyadicF_eq_k_log_of_le_two : H ≤ 2 → dyadicF H = kK * log H`
(at `H = 2` this is `1/2 - cC = kK * log 2`, not definitional).

Band formula (`dyadicF_eq_band`):
`dyadicF H = kK * log H + (2^n - 1) / H - n / 2`.
Halving identity (`dyadicF_sub_half`, item (2) of the delegate):
for `H > 2`, `dyadicF H - dyadicF (H/2) = 1/H - cC`.
Cap value: `dyadicF_four : dyadicF 4 = 3/4 - 2 * cC`.

Step inequality (1), the `fplus` inequalities (3), the sup bound
(4), telescoping (5) and optimality (6) are the remaining items of
lean-c325ddf29f73 and are not claimed here yet.
-/

namespace CollatzConjecture.DyadicPotential

open CollatzConjecture.PsiPruning

/-- Dyadic band index `n = ⌊log₂ H⌋₊`. -/
noncomputable def dyadicN (H : ℝ) : ℕ := ⌊Real.logb 2 H⌋₊

/-- Dyadic potential `f(H)`. -/
noncomputable def dyadicF (H : ℝ) : ℝ :=
  kK * Real.log (H / (2 : ℝ) ^ dyadicN H) +
    ((2 : ℝ) ^ dyadicN H - 1) / H - dyadicN H * cC

/-- `f₊(H) = max (f H) 0`. -/
noncomputable def dyadicFplus (H : ℝ) : ℝ := max (dyadicF H) 0

theorem kK_pos : 0 < kK := by
  unfold kK
  exact div_pos one_pos (mul_pos (by norm_num) log3_pos)

theorem cC_pos : 0 < cC := by
  rw [c_eq_k_log32]
  exact mul_pos kK_pos (Real.log_pos (by norm_num))

theorem logb_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = n := by
  rw [Real.logb, Real.log_pow]
  field_simp

theorem dyadicN_two_pow (n : ℕ) : dyadicN ((2 : ℝ) ^ n) = n := by
  unfold dyadicN
  rw [logb_two_pow, Nat.floor_natCast]

/-- Band bounds for `H ≥ 1`: `2^n ≤ H < 2^(n+1)`, `n = dyadicN H`. -/
theorem dyadicN_band {H : ℝ} (hH : 1 ≤ H) :
    (2 : ℝ) ^ dyadicN H ≤ H ∧ H < (2 : ℝ) ^ (dyadicN H + 1) := by
  have hlogb_nonneg : 0 ≤ Real.logb 2 H :=
    Real.logb_nonneg (by norm_num) hH
  have h1 : (dyadicN H : ℝ) ≤ Real.logb 2 H :=
    Nat.floor_le hlogb_nonneg
  have h2 : Real.logb 2 H < dyadicN H + 1 :=
    Nat.lt_floor_add_one _
  constructor
  · have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1
    rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num)
      (by linarith)] at h
    exact h
  · have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h2
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at h
    have hcast : ((dyadicN H : ℝ) + 1) = ((dyadicN H + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast, Real.rpow_natCast] at h
    exact h

/-- Band formula: `f(H) = k log H + (2^n - 1)/H - n/2`. -/
theorem dyadicF_eq_band {H : ℝ} (hH : 0 < H) :
    dyadicF H = kK * Real.log H +
      ((2 : ℝ) ^ dyadicN H - 1) / H - dyadicN H / 2 := by
  unfold dyadicF
  have hlog : Real.log (H / (2 : ℝ) ^ dyadicN H) =
      Real.log H - dyadicN H * Real.log 2 := by
    rw [Real.log_div (ne_of_gt hH) (by positivity), Real.log_pow]
  have hnc : (dyadicN H : ℝ) * cC +
      kK * ((dyadicN H : ℝ) * Real.log 2) = dyadicN H / 2 := by
    have h := c_add_k_log2
    have h' : (dyadicN H : ℝ) * (cC + kK * Real.log 2) =
        (dyadicN H : ℝ) * (1 / 2) := by rw [h]
    linarith [h']
  rw [hlog]
  linarith [hnc]

theorem dyadicF_two_pow (n : ℕ) :
    dyadicF ((2 : ℝ) ^ n) = 1 - (2 : ℝ) ^ (-(n : ℤ)) - n * cC := by
  unfold dyadicF
  rw [dyadicN_two_pow]
  have h1 : (2 : ℝ) ^ n / (2 : ℝ) ^ n = 1 := div_self (by positivity)
  rw [h1, Real.log_one]
  have h2 : ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n =
      1 - (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [sub_div, div_self (by positivity : (2 : ℝ) ^ n ≠ 0)]
    congr 1
    rw [zpow_neg, zpow_natCast]
    exact one_div _
  rw [h2]
  ring

theorem dyadicF_four : dyadicF 4 = 3 / 4 - 2 * cC := by
  have h := dyadicF_two_pow 2
  norm_num at h ⊢
  linarith [h]

theorem dyadicF_two : dyadicF 2 = kK * Real.log 2 := by
  have h := dyadicF_two_pow 1
  norm_num at h
  have hc := c_add_k_log2
  linarith [h, hc]

/-- For `H ≤ 2`, `f(H) = k log H` (at `H = 2` by continuity). -/
theorem dyadicF_eq_k_log_of_le_two {H : ℝ} (hH : 0 < H) (hH2 : H ≤ 2) :
    dyadicF H = kK * Real.log H := by
  rcases eq_or_lt_of_le hH2 with rfl | hlt
  · exact dyadicF_two
  · have hn : dyadicN H = 0 := by
      unfold dyadicN
      apply Nat.floor_eq_zero.mpr
      rw [Real.logb, div_lt_one (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
      exact Real.log_lt_log hH hlt
    unfold dyadicF
    rw [hn]
    simp

theorem dyadicN_half {H : ℝ} (hH : 2 < H) :
    dyadicN (H / 2) = dyadicN H - 1 ∧ 1 ≤ dyadicN H := by
  have hHpos : 0 < H := by linarith
  have hlogb : Real.logb 2 (H / 2) = Real.logb 2 H - 1 := by
    rw [Real.logb, Real.logb, Real.log_div (ne_of_gt hHpos) (by norm_num)]
    field_simp
  have hlogb_gt_one : 1 < Real.logb 2 H := by
    rw [Real.logb, lt_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
    simp only [one_mul]
    exact Real.log_lt_log (by norm_num) hH
  have hn1 : 1 ≤ dyadicN H := by
    unfold dyadicN
    exact Nat.floor_pos.mpr hlogb_gt_one.le
  refine ⟨?_, hn1⟩
  unfold dyadicN
  rw [hlogb]
  have hfloor : ⌊Real.logb 2 H - 1⌋₊ = ⌊Real.logb 2 H⌋₊ - 1 := by
    rw [Nat.floor_eq_iff (by linarith [hlogb_gt_one])]
    constructor
    · have h1 : (⌊Real.logb 2 H⌋₊ : ℝ) ≤ Real.logb 2 H :=
        Nat.floor_le (by linarith [hlogb_gt_one])
      have hn1' : 1 ≤ ⌊Real.logb 2 H⌋₊ := hn1
      have hcast : ((⌊Real.logb 2 H⌋₊ - 1 : ℕ) : ℝ) =
          (⌊Real.logb 2 H⌋₊ : ℝ) - 1 := by
        rw [Nat.cast_sub hn1']
        simp
      rw [hcast]
      linarith
    · have h2 : Real.logb 2 H < ⌊Real.logb 2 H⌋₊ + 1 :=
        Nat.lt_floor_add_one _
      have hn1' : 1 ≤ ⌊Real.logb 2 H⌋₊ := hn1
      have hcast : ((⌊Real.logb 2 H⌋₊ - 1 : ℕ) : ℝ) + 1 =
          (⌊Real.logb 2 H⌋₊ : ℝ) := by
        rw [Nat.cast_sub hn1']
        simp
      rw [hcast]
      linarith
  exact hfloor

/-- Item (2): halving identity for `H > 2`. -/
theorem dyadicF_sub_half {H : ℝ} (hH : 2 < H) :
    dyadicF H - dyadicF (H / 2) = 1 / H - cC := by
  have hHpos : 0 < H := by linarith
  obtain ⟨hnhalf, hn1⟩ := dyadicN_half hH
  rw [dyadicF_eq_band hHpos, dyadicF_eq_band (by linarith : (0 : ℝ) < H / 2),
    hnhalf]
  have hlog : Real.log (H / 2) = Real.log H - Real.log 2 :=
    Real.log_div (ne_of_gt hHpos) (by norm_num)
  rw [hlog]
  have hpow : (2 : ℝ) ^ (dyadicN H - 1) = (2 : ℝ) ^ dyadicN H / 2 := by
    obtain ⟨k, hk⟩ : ∃ k, dyadicN H = k + 1 := ⟨dyadicN H - 1, by omega⟩
    rw [hk]
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  rw [hpow]
  have hcast : ((dyadicN H - 1 : ℕ) : ℝ) = (dyadicN H : ℝ) - 1 := by
    rw [Nat.cast_sub hn1]
    simp
  rw [hcast]
  have hc := c_add_k_log2
  have hfrac : ((2 : ℝ) ^ dyadicN H - 1) / H -
      ((2 : ℝ) ^ dyadicN H / 2 - 1) / (H / 2) = 1 / H := by
    field_simp
    ring
  rw [mul_sub]
  linarith [hc, hfrac]

#print axioms dyadicF_eq_band
#print axioms dyadicF_two_pow
#print axioms dyadicF_four
#print axioms dyadicF_eq_k_log_of_le_two
#print axioms dyadicF_sub_half

end CollatzConjecture.DyadicPotential
