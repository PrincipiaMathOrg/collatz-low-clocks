import Collatz.Community.Ledger.CycleProfileComplexity
import Collatz.Community.Ledger.MerleTwoLogBound

/-!
# Rhin-free sparse-profile cycle exclusion

`CycleProfileComplexity` excludes integral cycle roots for sparse (near-periodic, few-edit)
height profiles under the explicit hypothesis `PeriodicRank.RhinTwoLogBound`, and only for
`log n > 2801`. Here the analytic input is replaced by results already landed unconditionally:
the `Logs23` bridge (`|s log 2 - n log 3| ≥ 10^-101` for `0 < n < qBr' ≈ 6.3·10^100`) and
Merle's `Logs23.two_log_lower_thm` (`n ≥ 2^334`). The result is `sparse_noisy_nonintegral`, valid
at every length `n`, with one explicit cost condition on `defectCost`. No new hypothesis is used.
-/
set_option maxRecDepth 16384
set_option exponentiation.threshold 500

namespace CollatzConjecture.DeRhinBridge

open RankBlockComplexity SparseProfileObstruction ProfileDenominatorGrowth
open BinaryAlphabet CycleProfileObstruction

/-- The landed bridge gives an absolute lower bound for the cycle log form below `qBr'`. -/
theorem cycle_log_form_bridge (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hk0 : 0 < w.length) (hk : w.length < Logs23.qBr') :
    (1 : ℝ) / 10 ^ 101 ≤ (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 := by
  have hpos := cycle_log_form_pos w hd
  have hg := Logs23.bridge_gap_thm w.length (w.sum : ℤ) hk0 hk
  have hv := Logs23.bridge_value_thm
  simp only [Int.cast_natCast] at hg
  rw [abs_of_pos hpos] at hg
  exact hv.trans hg

/-- Merle's unconditional bound for long cycles. -/
theorem cycle_log_form_merle (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hk : 2 ^ 334 ≤ w.length) :
    Real.exp (-(10 ^ 12 * ((Nat.log 2 w.length + 1 : ℕ) : ℝ) ^ 5)) ≤
      (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 := by
  have hpos := cycle_log_form_pos w hd
  have h := Logs23.two_log_lower_thm w.sum w.length hk
  rwa [abs_of_pos hpos] at h

/-- Generic core: any positive lower bound `δ` for the log form excludes integral
roots once `2^(H+1) n ≤ 3^(ell+1) δ`, with `ell = (n-1)/(8C)`. -/
theorem noisy_nonintegral_of_log_lower
    (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hpos : ∀ c ∈ a :: v, 0 < c) (hp : PrimitiveRotations (a :: v))
    (hden : 0 < cycleDenominator (a :: v)) (H : ℕ) (hH : ∀ r, height a v hcop r ≤ H)
    {d q e : ℕ} (hdpos : 0 < d) (hd : d < v.length + 1)
    (base : Fin (v.length + 1) → ℕ) (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, base r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiodic : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → base r = base z)
    (hedits : (editSet (height a v hcop) base).card ≤ e)
    (hsize : 2 * defectCost q d e + 1 ≤ v.length + 1)
    {δ : ℝ}
    (hδ : δ ≤ ((a :: v).sum : ℝ) * Real.log 2 - ((v.length + 1 : ℕ) : ℝ) * Real.log 3)
    (hcost : (2 : ℝ) ^ (H + 1) * ((v.length + 1 : ℕ) : ℝ) ≤
      (3 : ℝ) ^ ((v.length + 1 - 1) / (8 * defectCost q d e) + 1) * δ) :
    (cycleRoot (a :: v)).den ≠ 1 := by
  intro hint
  let n := v.length + 1
  let C := defectCost q d e
  let ω : ℝ := (2 : ℝ) ^ ((n : ℝ)⁻¹)
  have hn : 0 < n := by dsimp [n]; omega
  have hf := denominator_bound_from_actual_gap a v hcop hpos hp hden H hH
    hdpos hd base lo hi hsupport hperiodic hedits hsize
  have hbound : (3 : ℝ) ^ ((n - 1) / (8 * C)) * (ω ^ (a :: v).sum - 3) ≤
      (2 : ℝ) ^ (H + 1) := by
    simpa only [hint, Nat.cast_one, mul_one] using hf
  have hw : 1 < ω := Real.one_lt_rpow (by norm_num) (by positivity)
  have hω : ω ^ n = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have hg := cycle_dyadic_gap_pos (a :: v) rfl hden hw hω
  have hlog := RankDifferenceSupport.log_form_lt_scaled_gap hn hw hω hg
  -- hlog : S log 2 - n log 3 < n * g / 3
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set g := ω ^ (a :: v).sum - 3 with hgdef
  set X : ℝ := (3 : ℝ) ^ ((n - 1) / (8 * C)) with hX
  have hXpos : 0 < X := by positivity
  have h3 : 3 * δ < (n : ℝ) * g := by
    have := lt_of_le_of_lt hδ hlog
    linarith
  have hc : (2 : ℝ) ^ (H + 1) * n ≤ X * 3 * δ := by
    have : (3 : ℝ) ^ ((n - 1) / (8 * C) + 1) = X * 3 := by rw [pow_succ]
    rw [← this]; exact hcost
  have h4 : X * (3 * δ) < X * ((n : ℝ) * g) := mul_lt_mul_of_pos_left h3 hXpos
  have h5 : X * g * n ≤ (2 : ℝ) ^ (H + 1) * n := mul_le_mul_of_nonneg_right hbound hnr.le
  nlinarith

/-- Bridge range, natural-number cost condition (decidable for concrete data). -/
theorem bridge_noisy_nonintegral_nat
    (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hpos : ∀ c ∈ a :: v, 0 < c) (hp : PrimitiveRotations (a :: v))
    (hden : 0 < cycleDenominator (a :: v)) (H : ℕ) (hH : ∀ r, height a v hcop r ≤ H)
    {d q e : ℕ} (hdpos : 0 < d) (hd : d < v.length + 1)
    (base : Fin (v.length + 1) → ℕ) (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, base r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiodic : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → base r = base z)
    (hedits : (editSet (height a v hcop) base).card ≤ e)
    (hsize : 2 * defectCost q d e + 1 ≤ v.length + 1)
    (hk : v.length + 1 < Logs23.qBr')
    (hcost : 2 ^ (H + 1) * (v.length + 1) * 10 ^ 101 ≤
      3 ^ ((v.length + 1 - 1) / (8 * defectCost q d e) + 1)) :
    (cycleRoot (a :: v)).den ≠ 1 := by
  have hL := cycle_log_form_bridge (a :: v) hden (by rw [List.length_cons]; omega)
    (by rw [List.length_cons]; exact hk)
  rw [List.length_cons] at hL
  apply noisy_nonintegral_of_log_lower a v hcop hpos hp hden H hH hdpos hd base lo hi
    hsupport hperiodic hedits hsize hL
  have hc : ((2 ^ (H + 1) * (v.length + 1) * 10 ^ 101 : ℕ) : ℝ) ≤
      ((3 ^ ((v.length + 1 - 1) / (8 * defectCost q d e) + 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hcost
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hc
  simp only [Nat.cast_add, Nat.cast_one]
  have hT : (0 : ℝ) < 10 ^ 101 := by positivity
  generalize (10 : ℝ) ^ 101 = T at hT hc ⊢
  rw [mul_one_div]
  exact (le_div_iff₀ hT).mpr (by linarith)

/-- Arithmetic: the explicit real cost condition implies the natural-number one. -/
theorem bridge_cost_of_log {n C H : ℕ} (hn : 0 < n) (hC : 0 < C)
    (hHlog : (H : ℝ) ≤ Real.log n)
    (hcost : 8 * (C : ℝ) * (214 + 1.55 * Real.log n) ≤ (n : ℝ) - 1) :
    (2 : ℝ) ^ (H + 1) * (n : ℝ) ≤ (3 : ℝ) ^ ((n - 1) / (8 * C) + 1) * ((1 : ℝ) / 10 ^ 101) := by
  set L := Real.log n with hLdef
  set ell := (n - 1) / (8 * C) with hell
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hn)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  -- ell + 1 > (n-1)/(8C)
  have hdiv : n - 1 < 8 * C * (ell + 1) := Nat.lt_mul_div_succ (n - 1) (by omega)
  have hdivr : (n : ℝ) - 1 < 8 * (C : ℝ) * ((ell : ℝ) + 1) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hdiv
    rw [Nat.cast_sub (by omega : 1 ≤ n)] at h
    push_cast at h
    exact h
  have hE : 214 + 1.55 * L < (ell : ℝ) + 1 := by
    have h := lt_of_le_of_lt hcost hdivr
    exact lt_of_mul_lt_mul_left h (by positivity)
  -- logarithm constants
  have hl2lo := Real.log_two_gt_d9
  have hl2hi := Real.log_two_lt_d9
  set l2 := Real.log 2 with hl2def
  have hl3 : 19 * l2 ≤ 12 * Real.log 3 := by
    have h : ((2 : ℝ) ^ 19) ≤ (3 : ℝ) ^ 12 := by norm_num
    have hh := Real.log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at hh
    push_cast at hh
    linarith
  -- key log inequality
  have hkey : ((H : ℝ) + 338) * l2 + L ≤ ((ell : ℝ) + 1) * Real.log 3 := by
    have hEpos : (0 : ℝ) ≤ (ell : ℝ) + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hl3 hEpos
    have h2 : 0 ≤ ((ell : ℝ) + 1 - 214 - 1.55 * L) * l2 :=
      mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ (L - H) * l2 := mul_nonneg (by linarith) (by linarith)
    have h4 : 0 ≤ L * (l2 - 0.69) := mul_nonneg hL0 (by linarith)
    nlinarith
  have hpow : (2 : ℝ) ^ (H + 338) * n ≤ (3 : ℝ) ^ (ell + 1) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) hnr.ne', Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have h10 : (10 : ℝ) ^ 101 ≤ 2 ^ 337 := by norm_num
  have hT : (0 : ℝ) < 10 ^ 101 := by positivity
  rw [mul_one_div]
  apply (le_div_iff₀ hT).mpr
  calc (2 : ℝ) ^ (H + 1) * n * 10 ^ 101 ≤ (2 : ℝ) ^ (H + 1) * n * 2 ^ 337 :=
        mul_le_mul_of_nonneg_left h10 (by positivity)
    _ = (2 : ℝ) ^ (H + 338) * n := by
      rw [show H + 338 = (H + 1) + 337 by omega, pow_add]; ring
    _ ≤ _ := hpow

/-- Rhin-free sparse-profile exclusion below `qBr'` with an explicit log cost. -/
theorem bridge_noisy_nonintegral
    (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hpos : ∀ c ∈ a :: v, 0 < c) (hp : PrimitiveRotations (a :: v))
    (hden : 0 < cycleDenominator (a :: v)) (H : ℕ)
    (hH : ∀ r, height a v hcop r ≤ H) (hHlog : (H : ℝ) ≤ Real.log (v.length + 1 : ℕ))
    (hk : v.length + 1 < Logs23.qBr')
    {d q e : ℕ} (hdpos : 0 < d) (hd : d < v.length + 1)
    (base : Fin (v.length + 1) → ℕ) (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, base r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiod : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → base r = base z)
    (hedits : (editSet (height a v hcop) base).card ≤ e)
    (hcost : 8 * (defectCost q d e : ℝ) * (214 + 1.55 * Real.log (v.length + 1 : ℕ)) ≤
      ((v.length + 1 : ℕ) : ℝ) - 1) :
    (cycleRoot (a :: v)).den ≠ 1 := by
  have hdC : d ≤ defectCost q d e := by unfold defectCost; nlinarith
  have hC : 0 < defectCost q d e := lt_of_lt_of_le hdpos hdC
  have hsize : 2 * defectCost q d e + 1 ≤ v.length + 1 := by
    have hL0 : 0 ≤ Real.log (v.length + 1 : ℕ) := Real.log_nonneg (by simp)
    have hCr : (0 : ℝ) ≤ defectCost q d e := by positivity
    have h : (2 * (defectCost q d e : ℝ) + 1) ≤ ((v.length + 1 : ℕ) : ℝ) := by nlinarith
    exact_mod_cast h
  have hL := cycle_log_form_bridge (a :: v) hden (by rw [List.length_cons]; omega)
    (by rw [List.length_cons]; exact hk)
  rw [List.length_cons] at hL
  exact noisy_nonintegral_of_log_lower a v hcop hpos hp hden H hH hdpos hd base lo hi
    hsupport hperiod hedits hsize hL
    (bridge_cost_of_log (by omega) hC hHlog hcost)

/-- Merle range (n ≥ 2^334), real cost condition. -/
theorem merle_noisy_nonintegral
    (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hpos : ∀ c ∈ a :: v, 0 < c) (hp : PrimitiveRotations (a :: v))
    (hden : 0 < cycleDenominator (a :: v)) (H : ℕ) (hH : ∀ r, height a v hcop r ≤ H)
    {d q e : ℕ} (hdpos : 0 < d) (hd : d < v.length + 1)
    (base : Fin (v.length + 1) → ℕ) (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, base r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiodic : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → base r = base z)
    (hedits : (editSet (height a v hcop) base).card ≤ e)
    (hsize : 2 * defectCost q d e + 1 ≤ v.length + 1)
    (hk : 2 ^ 334 ≤ v.length + 1)
    (hcost : (2 : ℝ) ^ (H + 1) * ((v.length + 1 : ℕ) : ℝ) ≤
      (3 : ℝ) ^ ((v.length + 1 - 1) / (8 * defectCost q d e) + 1) *
        Real.exp (-(10 ^ 12 * ((Nat.log 2 (v.length + 1) + 1 : ℕ) : ℝ) ^ 5))) :
    (cycleRoot (a :: v)).den ≠ 1 := by
  have hL := cycle_log_form_merle (a :: v) hden (by rw [List.length_cons]; exact hk)
  rw [List.length_cons] at hL
  exact noisy_nonintegral_of_log_lower a v hcop hpos hp hden H hH hdpos hd base lo hi
    hsupport hperiodic hedits hsize hL hcost

/-- Arithmetic for the Merle range: explicit real cost implies the exponential one. -/
theorem merle_cost_of_log {n C H : ℕ} (hn : 0 < n) (hC : 0 < C)
    (hHlog : (H : ℝ) ≤ Real.log n)
    (hcost : 8 * (C : ℝ) * (214 + 1.55 * Real.log n +
      10 ^ 12 * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 5) ≤ (n : ℝ) - 1) :
    (2 : ℝ) ^ (H + 1) * (n : ℝ) ≤ (3 : ℝ) ^ ((n - 1) / (8 * C) + 1) *
      Real.exp (-(10 ^ 12 * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 5)) := by
  have hM0 : (0 : ℝ) ≤ 10 ^ 12 * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 5 := by positivity
  set L := Real.log n with hLdef
  set M : ℝ := 10 ^ 12 * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 5 with hMdef
  set ell := (n - 1) / (8 * C) with hell
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hn)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  have hdiv : n - 1 < 8 * C * (ell + 1) := Nat.lt_mul_div_succ (n - 1) (by omega)
  have hdivr : (n : ℝ) - 1 < 8 * (C : ℝ) * ((ell : ℝ) + 1) := by
    have h := (Nat.cast_lt (α := ℝ)).mpr hdiv
    rw [Nat.cast_sub (by omega : 1 ≤ n)] at h
    push_cast at h
    exact h
  have hE : 214 + 1.55 * L + M < (ell : ℝ) + 1 := by
    have h := lt_of_le_of_lt hcost hdivr
    exact lt_of_mul_lt_mul_left h (by positivity)
  have hl2lo := Real.log_two_gt_d9
  have hl2hi := Real.log_two_lt_d9
  set l2 := Real.log 2 with hl2def
  have hl3 : 19 * l2 ≤ 12 * Real.log 3 := by
    have h : ((2 : ℝ) ^ 19) ≤ (3 : ℝ) ^ 12 := by norm_num
    have hh := Real.log_le_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at hh
    push_cast at hh
    linarith
  have hkey : ((H : ℝ) + 1) * l2 + L + M ≤ ((ell : ℝ) + 1) * Real.log 3 := by
    have hEpos : (0 : ℝ) ≤ (ell : ℝ) + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hl3 hEpos
    have h2 : 0 ≤ ((ell : ℝ) + 1 - 214 - 1.55 * L - M) * l2 :=
      mul_nonneg (by linarith) (by linarith)
    have h3 : 0 ≤ (L - H) * l2 := mul_nonneg (by linarith) (by linarith)
    have h4 : 0 ≤ L * (l2 - 0.69) := mul_nonneg hL0 (by linarith)
    have h5 : 0 ≤ M * (l2 - 0.69) := mul_nonneg hM0 (by linarith)
    nlinarith
  have hpow : (2 : ℝ) ^ (H + 1) * n * Real.exp M ≤ (3 : ℝ) ^ (ell + 1) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (Real.exp_pos M).ne', Real.log_exp,
      Real.log_mul (by positivity) hnr.ne', Real.log_pow, Real.log_pow]
    push_cast
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos M)]
  exact hpow

theorem qBr'_gt : (2 : ℕ) ^ 334 < Logs23.qBr' := by
  unfold Logs23.qBr'; norm_num

/-- Rhin-free sparse-profile exclusion at every length, with one explicit cost condition. -/
theorem sparse_noisy_nonintegral
    (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hpos : ∀ c ∈ a :: v, 0 < c) (hp : PrimitiveRotations (a :: v))
    (hden : 0 < cycleDenominator (a :: v)) (H : ℕ)
    (hH : ∀ r, height a v hcop r ≤ H) (hHlog : (H : ℝ) ≤ Real.log (v.length + 1 : ℕ))
    {d q e : ℕ} (hdpos : 0 < d) (hd : d < v.length + 1)
    (base : Fin (v.length + 1) → ℕ) (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, base r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiod : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → base r = base z)
    (hedits : (editSet (height a v hcop) base).card ≤ e)
    (hcost : 8 * (defectCost q d e : ℝ) * (214 + 1.55 * Real.log (v.length + 1 : ℕ) +
      (if v.length + 1 < Logs23.qBr' then 0 else
        10 ^ 12 * ((Nat.log 2 (v.length + 1) + 1 : ℕ) : ℝ) ^ 5)) ≤
      ((v.length + 1 : ℕ) : ℝ) - 1) :
    (cycleRoot (a :: v)).den ≠ 1 := by
  have hdC : d ≤ defectCost q d e := by unfold defectCost; nlinarith
  have hC : 0 < defectCost q d e := lt_of_lt_of_le hdpos hdC
  have hM0 : (0 : ℝ) ≤ 10 ^ 12 * ((Nat.log 2 (v.length + 1) + 1 : ℕ) : ℝ) ^ 5 := by positivity
  have hCr : (0 : ℝ) ≤ defectCost q d e := by positivity
  by_cases hk : v.length + 1 < Logs23.qBr'
  · rw [if_pos hk, add_zero] at hcost
    exact bridge_noisy_nonintegral a v hcop hpos hp hden H hH hHlog hk hdpos hd base lo hi
      hsupport hperiod hedits hcost
  · rw [if_neg hk] at hcost
    have hsize : 2 * defectCost q d e + 1 ≤ v.length + 1 := by
      clear hk
      have hL0 : 0 ≤ Real.log (v.length + 1 : ℕ) := Real.log_nonneg (by simp)
      have p1 := mul_nonneg hCr hL0
      have p2 := mul_nonneg hCr hM0
      have h : (2 * (defectCost q d e : ℝ) + 1) ≤ ((v.length + 1 : ℕ) : ℝ) := by linarith
      exact_mod_cast h
    have hk' : 2 ^ 334 ≤ v.length + 1 := le_of_lt (lt_of_lt_of_le qBr'_gt (not_lt.mp hk))
    exact merle_noisy_nonintegral a v hcop hpos hp hden H hH hdpos hd base lo hi hsupport
      hperiod hedits hsize hk' (merle_cost_of_log (by omega) hC hHlog hcost)

#print axioms cycle_log_form_bridge
#print axioms noisy_nonintegral_of_log_lower
#print axioms bridge_noisy_nonintegral
#print axioms sparse_noisy_nonintegral

end CollatzConjecture.DeRhinBridge
