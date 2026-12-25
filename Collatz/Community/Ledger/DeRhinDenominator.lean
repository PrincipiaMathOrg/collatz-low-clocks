import Collatz.Community.Ledger.CycleProfileComplexity
import Collatz.Community.Ledger.MerleTwoLogBound

/-!
# Rhin-free denominator growth for sparse cycle profiles

`ProfileDenominatorGrowth.log_denominator_lower_bound`, `denominator_exponential_bound` and
`eventually_superpolynomial_denominators` assume `PeriodicRank.RhinTwoLogBound`. Here the
analytic input is replaced by the landed unconditional bounds: the `Logs23` bridge
(`n < qBr'`) and Merle's `Logs23.two_log_lower_thm` (`n ≥ 2^334`). A generic version takes
any positive lower bound `δ` for the cycle log form. The superpolynomial theorem is obtained
with exactly the original statement minus `hrhin`.
-/
set_option maxRecDepth 16384
set_option exponentiation.threshold 500

namespace CollatzConjecture.DeRhinDenominator

open RankBlockComplexity SparseProfileObstruction ProfileDenominatorGrowth
open BinaryAlphabet CycleProfileObstruction Filter
open scoped Topology

/-- Bridge range (copied from the de-Rhin bridge, to stay self-contained). -/
theorem log_form_bridge (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hk0 : 0 < w.length) (hk : w.length < Logs23.qBr') :
    (1 : ℝ) / 10 ^ 101 ≤ (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 := by
  have hpos := cycle_log_form_pos w hd
  have hg := Logs23.bridge_gap_thm w.length (w.sum : ℤ) hk0 hk
  have hv := Logs23.bridge_value_thm
  simp only [Int.cast_natCast] at hg
  rw [abs_of_pos hpos] at hg
  exact hv.trans hg

theorem log_form_merle (w : List ℕ) (hd : 0 < cycleDenominator w)
    (hk : 2 ^ 334 ≤ w.length) :
    Real.exp (-(10 ^ 12 * ((Nat.log 2 w.length + 1 : ℕ) : ℝ) ^ 5)) ≤
      (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 := by
  have hpos := cycle_log_form_pos w hd
  have h := Logs23.two_log_lower_thm w.sum w.length hk
  rwa [abs_of_pos hpos] at h

theorem qBr'_gt_pow : (2 : ℕ) ^ 334 < Logs23.qBr' := by
  unfold Logs23.qBr'; norm_num

/-- One unconditional lower bound valid at every positive length. -/
theorem log_form_uniform (w : List ℕ) (hd : 0 < cycleDenominator w) (hk0 : 0 < w.length) :
    (1 : ℝ) / 10 ^ 101 * Real.exp (-(10 ^ 12 * ((Nat.log 2 w.length + 1 : ℕ) : ℝ) ^ 5)) ≤
      (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 := by
  have he1 : Real.exp (-(10 ^ 12 * ((Nat.log 2 w.length + 1 : ℕ) : ℝ) ^ 5)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : (0 : ℝ) ≤ 10 ^ 12 * ((Nat.log 2 w.length + 1 : ℕ) : ℝ) ^ 5 := by positivity
    linarith
  have he0 : 0 < Real.exp (-(10 ^ 12 * ((Nat.log 2 w.length + 1 : ℕ) : ℝ) ^ 5)) :=
    Real.exp_pos _
  by_cases hk : w.length < Logs23.qBr'
  · have hb := log_form_bridge w hd hk0 hk
    have : (1 : ℝ) / 10 ^ 101 * Real.exp (-(10 ^ 12 * ((Nat.log 2 w.length + 1 : ℕ) : ℝ) ^ 5))
        ≤ (1 : ℝ) / 10 ^ 101 := by
      have h0 : (0 : ℝ) ≤ 1 / 10 ^ 101 := by positivity
      exact mul_le_of_le_one_right h0 he1
    exact le_trans this hb
  · have hk' : 2 ^ 334 ≤ w.length := le_of_lt (lt_of_lt_of_le qBr'_gt_pow (not_lt.mp hk))
    have hm := log_form_merle w hd hk'
    have : (1 : ℝ) / 10 ^ 101 * Real.exp (-(10 ^ 12 * ((Nat.log 2 w.length + 1 : ℕ) : ℝ) ^ 5))
        ≤ Real.exp (-(10 ^ 12 * ((Nat.log 2 w.length + 1 : ℕ) : ℝ) ^ 5)) := by
      have h1 : (1 : ℝ) / 10 ^ 101 ≤ 1 := by norm_num
      exact mul_le_of_le_one_left he0.le h1
    exact le_trans this hm

/-- Generic Rhin-free log-denominator bound: any positive lower bound `δ` on the log form. -/
theorem log_denominator_lower_bound_of_log_lower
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
    {δ : ℝ} (hδpos : 0 < δ)
    (hδ : δ ≤ ((a :: v).sum : ℝ) * Real.log 2 - ((v.length + 1 : ℕ) : ℝ) * Real.log 3) :
    (Real.log 3 / 8) * ((v.length + 1 : ℕ) : ℝ) / (defectCost q d e : ℝ) -
        ((H : ℝ) + 1) * Real.log 2 - Real.log (v.length + 1 : ℕ) + Real.log δ <
      Real.log ((cycleRoot (a :: v)).den : ℝ) := by
  let n := v.length + 1
  let C := defectCost q d e
  let ω : ℝ := (2 : ℝ) ^ ((n : ℝ)⁻¹)
  have hn : 0 < n := by dsimp [n]; omega
  have hdC : d ≤ C := by dsimp [C, defectCost]; nlinarith
  have hC : 0 < C := lt_of_lt_of_le hdpos hdC
  have hf := denominator_bound_from_actual_gap a v hcop hpos hp hden H hH
    hdpos hd base lo hi hsupport hperiodic hedits hsize
  have hw : 1 < ω := Real.one_lt_rpow (by norm_num) (by positivity)
  have hω : ω ^ n = 2 := Real.rpow_inv_natCast_pow (by norm_num) (by omega)
  have hg := cycle_dyadic_gap_pos (a :: v) rfl hden hw hω
  have hlog := RankDifferenceSupport.log_form_lt_scaled_gap hn hw hω hg
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hb : (0 : ℝ) < (cycleRoot (a :: v)).den := by exact_mod_cast Rat.den_pos _
  set g := ω ^ (a :: v).sum - 3 with hgdef
  set ell := (n - 1) / (8 * C) with hell
  set X : ℝ := (3 : ℝ) ^ ell with hX
  have hXpos : 0 < X := by positivity
  have hbound : X * g ≤ (2 : ℝ) ^ (H + 1) * ((cycleRoot (a :: v)).den : ℝ) := hf
  have h3 : 3 * δ < (n : ℝ) * g := by
    have := lt_of_le_of_lt hδ hlog
    linarith
  -- X * 3 * δ < n * 2^(H+1) * den
  have hmain : X * 3 * δ < (n : ℝ) * ((2 : ℝ) ^ (H + 1) * ((cycleRoot (a :: v)).den : ℝ)) := by
    have h4 : X * (3 * δ) < X * ((n : ℝ) * g) := mul_lt_mul_of_pos_left h3 hXpos
    have h5 : (n : ℝ) * (X * g) ≤ (n : ℝ) * ((2 : ℝ) ^ (H + 1) *
        ((cycleRoot (a :: v)).den : ℝ)) := mul_le_mul_of_nonneg_left hbound hnr.le
    nlinarith
  have hL := Real.log_lt_log (by positivity) hmain
  have e1 : Real.log (X * 3 * δ) = (ell : ℝ) * Real.log 3 + Real.log 3 + Real.log δ := by
    rw [Real.log_mul (by positivity) hδpos.ne', Real.log_mul hXpos.ne' (by norm_num), hX,
      Real.log_pow]
  have e2 : Real.log ((n : ℝ) * ((2 : ℝ) ^ (H + 1) * ((cycleRoot (a :: v)).den : ℝ))) =
      Real.log n + ((H : ℝ) + 1) * Real.log 2 + Real.log ((cycleRoot (a :: v)).den : ℝ) := by
    rw [Real.log_mul hnr.ne' (by positivity), Real.log_mul (by positivity) hb.ne', Real.log_pow]
    push_cast; ring
  rw [e1, e2] at hL
  have hell := short_block_length_lower hn hC
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hscale := mul_le_mul_of_nonneg_right hell hl3.le
  have he : (Real.log 3 / 8) * (n : ℝ) / (C : ℝ) =
      ((n : ℝ) / (8 * (C : ℝ))) * Real.log 3 := by ring
  change (Real.log 3 / 8) * (n : ℝ) / (C : ℝ) - ((H : ℝ) + 1) * Real.log 2 -
      Real.log n + Real.log δ < Real.log ((cycleRoot (a :: v)).den : ℝ)
  rw [he]
  linarith

/-- Bridge range: `n < qBr'`. -/
theorem log_denominator_lower_bound_bridge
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
    (hk : v.length + 1 < Logs23.qBr') :
    (Real.log 3 / 8) * ((v.length + 1 : ℕ) : ℝ) / (defectCost q d e : ℝ) -
        ((H : ℝ) + 1) * Real.log 2 - Real.log (v.length + 1 : ℕ) - 101 * Real.log 10 <
      Real.log ((cycleRoot (a :: v)).den : ℝ) := by
  have hL := log_form_bridge (a :: v) hden (by rw [List.length_cons]; omega)
    (by rw [List.length_cons]; exact hk)
  rw [List.length_cons] at hL
  have h := log_denominator_lower_bound_of_log_lower a v hcop hpos hp hden H hH hdpos hd base
    lo hi hsupport hperiodic hedits hsize (by positivity) hL
  have hl : Real.log ((1 : ℝ) / 10 ^ 101) = -(101 * Real.log 10) := by
    rw [one_div, Real.log_inv, Real.log_pow]; push_cast; ring
  rw [hl] at h
  linarith

/-- Uniform, every length (bridge below `qBr'`, Merle above). -/
theorem log_denominator_lower_bound_unconditional
    (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hpos : ∀ c ∈ a :: v, 0 < c) (hp : PrimitiveRotations (a :: v))
    (hden : 0 < cycleDenominator (a :: v)) (H : ℕ) (hH : ∀ r, height a v hcop r ≤ H)
    {d q e : ℕ} (hdpos : 0 < d) (hd : d < v.length + 1)
    (base : Fin (v.length + 1) → ℕ) (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, base r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiodic : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → base r = base z)
    (hedits : (editSet (height a v hcop) base).card ≤ e)
    (hsize : 2 * defectCost q d e + 1 ≤ v.length + 1) :
    (Real.log 3 / 8) * ((v.length + 1 : ℕ) : ℝ) / (defectCost q d e : ℝ) -
        ((H : ℝ) + 1) * Real.log 2 - Real.log (v.length + 1 : ℕ) - 101 * Real.log 10 -
        10 ^ 12 * ((Nat.log 2 (v.length + 1) + 1 : ℕ) : ℝ) ^ 5 <
      Real.log ((cycleRoot (a :: v)).den : ℝ) := by
  have hL := log_form_uniform (a :: v) hden (by rw [List.length_cons]; omega)
  rw [List.length_cons] at hL
  have h := log_denominator_lower_bound_of_log_lower a v hcop hpos hp hden H hH hdpos hd base
    lo hi hsupport hperiodic hedits hsize (by positivity) hL
  have hl : Real.log ((1 : ℝ) / 10 ^ 101 *
      Real.exp (-(10 ^ 12 * ((Nat.log 2 (v.length + 1) + 1 : ℕ) : ℝ) ^ 5))) =
      -(101 * Real.log 10) - 10 ^ 12 * ((Nat.log 2 (v.length + 1) + 1 : ℕ) : ℝ) ^ 5 := by
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, one_div,
      Real.log_inv, Real.log_pow]
    push_cast; ring
  rw [hl] at h
  linarith

/-- Exponential form of the uniform bound (replaces `denominator_exponential_bound`). -/
theorem denominator_exponential_bound_unconditional
    (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1))
    (hpos : ∀ c ∈ a :: v, 0 < c) (hp : PrimitiveRotations (a :: v))
    (hden : 0 < cycleDenominator (a :: v)) (H : ℕ) (hH : ∀ r, height a v hcop r ≤ H)
    {d q e : ℕ} (hdpos : 0 < d) (hd : d < v.length + 1)
    (base : Fin (v.length + 1) → ℕ) (lo hi : Fin q → ℕ)
    (hsupport : ∀ r, base r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiodic : ∀ j (r z : Fin (v.length + 1)),
      lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → base r = base z)
    (hedits : (editSet (height a v hcop) base).card ≤ e)
    (hsize : 2 * defectCost q d e + 1 ≤ v.length + 1) :
    Real.exp ((Real.log 3 / 8) * ((v.length + 1 : ℕ) : ℝ) / (defectCost q d e : ℝ) -
        ((H : ℝ) + 1) * Real.log 2 - Real.log (v.length + 1 : ℕ) - 101 * Real.log 10 -
        10 ^ 12 * ((Nat.log 2 (v.length + 1) + 1 : ℕ) : ℝ) ^ 5) <
      ((cycleRoot (a :: v)).den : ℝ) := by
  have hh := log_denominator_lower_bound_unconditional a v hcop hpos hp hden H hH hdpos hd base
    lo hi hsupport hperiodic hedits hsize
  have hb : (0 : ℝ) < (cycleRoot (a :: v)).den := by exact_mod_cast Rat.den_pos _
  simpa only [Real.exp_log hb] using Real.exp_lt_exp.mpr hh

/-- Bridge-range exponential form. -/
theorem denominator_exponential_bound_bridge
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
    (hk : v.length + 1 < Logs23.qBr') :
    Real.exp ((Real.log 3 / 8) * ((v.length + 1 : ℕ) : ℝ) / (defectCost q d e : ℝ) -
        ((H : ℝ) + 1) * Real.log 2 - Real.log (v.length + 1 : ℕ) - 101 * Real.log 10) <
      ((cycleRoot (a :: v)).den : ℝ) := by
  have hh := log_denominator_lower_bound_bridge a v hcop hpos hp hden H hH hdpos hd base
    lo hi hsupport hperiodic hedits hsize hk
  have hb : (0 : ℝ) < (cycleRoot (a :: v)).den := by exact_mod_cast Rat.den_pos _
  simpa only [Real.exp_log hb] using Real.exp_lt_exp.mpr hh

/-- Exactly the conclusion of `ProfileDenominatorGrowth.log_denominator_lower_bound`, without
`hrhin`, on `10^8 ≤ n < qBr'`. -/
theorem log_denominator_lower_bound_bridge_original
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
    (hn8 : 10 ^ 8 ≤ v.length + 1) (hk : v.length + 1 < Logs23.qBr') :
    Real.log ((cycleRoot (a :: v)).den : ℝ) ≥
      (Real.log 3 / 8) * ((v.length + 1 : ℕ) : ℝ) / (defectCost q d e : ℝ) -
        (H : ℝ) * Real.log 2 - 15 * Real.log (v.length + 1 : ℕ) - Real.log 969 := by
  have h := log_denominator_lower_bound_bridge a v hcop hpos hp hden H hH hdpos hd base
    lo hi hsupport hperiodic hedits hsize hk
  have hnr : ((10 : ℝ) ^ 8) ≤ ((v.length + 1 : ℕ) : ℝ) := by exact_mod_cast hn8
  have hln : Real.log ((10 : ℝ) ^ 8) ≤ Real.log ((v.length + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) hnr
  rw [Real.log_pow] at hln
  have hl10 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have h2 : Real.log 2 ≤ Real.log 969 := Real.log_le_log (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat] at hln
  linarith

/-- Exactly the conclusion of `ProfileDenominatorGrowth.denominator_exponential_bound`, without
`hrhin`, on `10^8 ≤ n < qBr'`. -/
theorem denominator_exponential_bound_bridge_original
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
    (hn8 : 10 ^ 8 ≤ v.length + 1) (hk : v.length + 1 < Logs23.qBr') :
    Real.exp ((Real.log 3 / 8) * ((v.length + 1 : ℕ) : ℝ) / (defectCost q d e : ℝ) -
      (H : ℝ) * Real.log 2 - 15 * Real.log (v.length + 1 : ℕ) - Real.log 969) ≤
        ((cycleRoot (a :: v)).den : ℝ) := by
  have hh := log_denominator_lower_bound_bridge_original a v hcop hpos hp hden H hH hdpos hd
    base lo hi hsupport hperiodic hedits hsize hn8 hk
  have hb : (0 : ℝ) < (cycleRoot (a :: v)).den := by exact_mod_cast Rat.den_pos _
  simpa only [Real.exp_log hb] using Real.exp_le_exp.mpr hh

/-- `Nat.log 2 n + 1 ≤ 3 log n` for `n ≥ 2`. -/
theorem natLog_succ_le {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℝ) ≤ 3 * Real.log n := by
  have hpow : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpowr : (2 : ℝ) ^ Nat.log 2 n ≤ n := by exact_mod_cast hpow
  have hl := Real.log_le_log (by positivity) hpowr
  rw [Real.log_pow] at hl
  have hl2 := Real.log_two_gt_d9
  have hln2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  push_cast
  have hk0 : (0 : ℝ) ≤ Nat.log 2 n := by positivity
  nlinarith

theorem exists_power_growth_cutoff_unconditional {ε : ℝ} (hε : 0 < ε) (H P : ℕ) :
    ∃ K : ℕ, 2 ≤ K ∧ ∀ n : ℕ, K ≤ n →
      3 < (n : ℝ) ^ ε ∧
      ((P : ℝ) + 1) * Real.log n + ((H : ℝ) + 1) * Real.log 2 + 101 * Real.log 10 +
        10 ^ 12 * (3 * Real.log n) ^ 5 < (Real.log 3 / 8) * (n : ℝ) ^ ε := by
  let B : ℝ := ((H : ℝ) + 1) * Real.log 2 + 101 * Real.log 10
  have hlog : Tendsto (fun x : ℝ => Real.log x / x ^ ε) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
  have hlog5 : Tendsto (fun x : ℝ => Real.log x ^ ((5 : ℕ) : ℝ) / x ^ ε) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop ((5 : ℕ) : ℝ) hε).tendsto_div_nhds_zero
  have hconst : Tendsto (fun x : ℝ => B / x ^ ε) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hε)
  have hlim : Tendsto (fun x : ℝ =>
      (((P : ℝ) + 1) * Real.log x + B + 10 ^ 12 * 243 * Real.log x ^ ((5 : ℕ) : ℝ)) / x ^ ε)
      atTop (𝓝 0) := by
    have he : (fun x : ℝ =>
        (((P : ℝ) + 1) * Real.log x + B + 10 ^ 12 * 243 * Real.log x ^ ((5 : ℕ) : ℝ)) / x ^ ε) =
        (fun x : ℝ => ((P : ℝ) + 1) * (Real.log x / x ^ ε) + B / x ^ ε +
          (10 ^ 12 * 243) * (Real.log x ^ ((5 : ℕ) : ℝ) / x ^ ε)) := by
      funext x
      ring
    rw [he]
    simpa using ((hlog.const_mul ((P : ℝ) + 1)).add hconst).add (hlog5.const_mul (10 ^ 12 * 243))
  have he₁ : ∀ᶠ x : ℝ in atTop, 3 < x ^ ε :=
    (tendsto_rpow_atTop hε).eventually (eventually_gt_atTop 3)
  have he₂ : ∀ᶠ x : ℝ in atTop,
      (((P : ℝ) + 1) * Real.log x + B + 10 ^ 12 * 243 * Real.log x ^ ((5 : ℕ) : ℝ)) / x ^ ε <
        Real.log 3 / 8 :=
    hlim.eventually (gt_mem_nhds (by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); positivity))
  obtain ⟨A, hA⟩ := eventually_atTop.mp (he₁.and he₂)
  obtain ⟨K, hK⟩ := exists_nat_ge (max A 2)
  refine ⟨K, by have hh := le_trans (le_max_right A 2) hK; exact_mod_cast hh, ?_⟩
  intro n hn
  have hn₁ : (2 : ℝ) ≤ n := le_trans (le_trans (le_max_right A 2) hK) (by exact_mod_cast hn)
  obtain ⟨hpow, hm⟩ := hA n (le_trans (le_trans (le_max_left A 2) hK) (by exact_mod_cast hn))
  refine ⟨hpow, ?_⟩
  have hx : 0 < (n : ℝ) ^ ε := Real.rpow_pos_of_pos (by linarith) _
  have hh := (div_lt_iff₀ hx).mp hm
  rw [Real.rpow_natCast] at hh
  dsimp [B] at hh
  have h5 : (3 * Real.log n) ^ 5 = 243 * Real.log n ^ 5 := by ring
  rw [h5]
  linarith

/-- `eventually_superpolynomial_denominators` with exactly the original statement minus
`hrhin`: Rhin is not needed at all (bridge below `qBr'`, Merle above). -/
theorem eventually_superpolynomial_denominators_unconditional
    {ε : ℝ} (hε : 0 < ε) (H P : ℕ) :
    ∃ K : ℕ, ∀ (a : ℕ) (v : List ℕ) (hcop : Nat.Coprime (a :: v).sum (v.length + 1)),
      K ≤ v.length + 1 → (∀ c ∈ a :: v, 0 < c) → PrimitiveRotations (a :: v) →
      0 < cycleDenominator (a :: v) → (∀ r, height a v hcop r ≤ H) →
      ∀ {d q e : ℕ}, 0 < d → d < v.length + 1 →
      ∀ (base : Fin (v.length + 1) → ℕ) (lo hi : Fin q → ℕ),
      (∀ r, base r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j) →
      (∀ j (r z : Fin (v.length + 1)),
        lo j ≤ r.val → z.val ≤ hi j → r.val + d = z.val → base r = base z) →
      (editSet (height a v hcop) base).card ≤ e →
      (defectCost q d e : ℝ) ≤ ((v.length + 1 : ℕ) : ℝ) ^ (1 - ε) →
      (((v.length + 1 : ℕ) : ℝ) ^ P) < ((cycleRoot (a :: v)).den : ℝ) := by
  obtain ⟨K, hK₂, hK⟩ := exists_power_growth_cutoff_unconditional hε H P
  refine ⟨K, ?_⟩
  intro a v hcop hn hpos hp hden hH d q e hdpos hd base lo hi hsupport hperiodic hedits hcost
  let n := v.length + 1
  let C := defectCost q d e
  have hn2 : 2 ≤ n := le_trans hK₂ hn
  have hnreal : (0 : ℝ) < n := by dsimp [n]; positivity
  have hdC : d ≤ C := by dsimp [C, defectCost]; nlinarith
  have hC : 0 < C := lt_of_lt_of_le hdpos hdC
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  obtain ⟨hpow, hmargin⟩ := hK n hn
  have hprod : (C : ℝ) * (n : ℝ) ^ ε ≤ n := by
    have hh := mul_le_mul_of_nonneg_right hcost (Real.rpow_nonneg hnreal.le ε)
    have he : (n : ℝ) ^ (1 - ε) * (n : ℝ) ^ ε = n := by
      rw [← Real.rpow_add hnreal]
      simp
    rwa [he] at hh
  have hsize : 2 * C + 1 ≤ n := by
    have hh := mul_lt_mul_of_pos_left hpow hCr
    have hsmall : (2 * C : ℕ) < n := by exact_mod_cast (show 2 * (C : ℝ) < n by nlinarith)
    omega
  have hratio : (n : ℝ) ^ ε ≤ (n : ℝ) / (C : ℝ) := by
    apply (le_div_iff₀ hCr).mpr
    nlinarith
  have hb := log_denominator_lower_bound_unconditional a v hcop hpos hp hden H hH hdpos hd base
    lo hi hsupport hperiodic hedits hsize
  have hl3 : 0 < Real.log 3 / 8 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); positivity
  have hscaled := mul_le_mul_of_nonneg_left hratio hl3.le
  have hnl := natLog_succ_le hn2
  have hnl0 : (0 : ℝ) ≤ ((Nat.log 2 n + 1 : ℕ) : ℝ) := by positivity
  have h5 : ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 5 ≤ (3 * Real.log n) ^ 5 :=
    pow_le_pow_left₀ hnl0 hnl 5
  have hlog : (P : ℝ) * Real.log n < Real.log ((cycleRoot (a :: v)).den : ℝ) := by
    change (Real.log 3 / 8) * (n : ℝ) / (C : ℝ) - ((H : ℝ) + 1) * Real.log 2 - Real.log n -
      101 * Real.log 10 - 10 ^ 12 * ((Nat.log 2 n + 1 : ℕ) : ℝ) ^ 5 <
      Real.log ((cycleRoot (a :: v)).den : ℝ) at hb
    rw [mul_div_assoc] at hb
    have hln0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    linarith [hmargin, hscaled]
  apply (Real.log_lt_log_iff (pow_pos hnreal P) (by exact_mod_cast Rat.den_pos _)).mp
  simpa only [Real.log_pow] using hlog

#print axioms log_form_uniform
#print axioms log_denominator_lower_bound_of_log_lower
#print axioms log_denominator_lower_bound_bridge
#print axioms log_denominator_lower_bound_unconditional
#print axioms denominator_exponential_bound_unconditional
#print axioms denominator_exponential_bound_bridge
#print axioms log_denominator_lower_bound_bridge_original
#print axioms denominator_exponential_bound_bridge_original
#print axioms eventually_superpolynomial_denominators_unconditional

end CollatzConjecture.DeRhinDenominator
