import Mathlib

/-!
# Order-nesting thresholds (abstract-conditional)

Exact threshold arithmetic and interval nesting for the DEAC/EACD
winning-set endpoints in the paper order-table nesting theorem
(n-01c3eb7485).

IMPORTANT SCOPE: no concrete `W^order_delta` winning-set definitions
were found in the Lean ledger, so the five-set chain below is stated
ONLY abstract-conditionally: the paper identifications/inclusions for
`W^ECDA`, `W^CDEA`, `W^DEAC`, `W^EACD`, `W^ACDE` are explicit
hypotheses, not Lean-established facts.  In particular the delta=1
CDEA/ECDA inclusions are hypotheses here, not derived from arithmetic.
Gamma/mu bounds are NOT claimed.
-/

namespace OrderNestingThresholds

/-- DEAC winning-set endpoint `10 / (2^(delta+5) - 13)` (paper). -/
noncomputable def thrDEAC (delta : ℕ) : ℝ := 10 / ((2 : ℝ) ^ (delta + 5) - 13)

/-- EACD winning-set endpoint `2 / (2^delta - 1)` for `delta ≥ 2` (paper).
At `delta = 1` the paper endpoint is `22 / 13`, handled separately. -/
noncomputable def thrEACD (delta : ℕ) : ℝ := 2 / ((2 : ℝ) ^ delta - 1)

/-- Exact threshold arithmetic for `delta ≥ 2`:
`0 < thrDEAC delta < thrEACD delta < 2`. -/
theorem thresholds_ge_two {delta : ℕ} (hdelta : 2 ≤ delta) :
    0 < thrDEAC delta ∧ thrDEAC delta < thrEACD delta ∧ thrEACD delta < 2 := by
  set x : ℝ := (2 : ℝ) ^ delta with hxdef
  have hx : 4 ≤ x := by
    rw [hxdef]
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hdelta
    norm_num at h
    exact h
  have hpow : (2 : ℝ) ^ (delta + 5) = 32 * x := by
    rw [pow_add, hxdef]; norm_num; ring
  have hden1 : 0 < (2 : ℝ) ^ (delta + 5) - 13 := by rw [hpow]; linarith
  have hden2 : 0 < x - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold thrDEAC
    positivity
  · unfold thrDEAC thrEACD
    rw [hpow, ← hxdef, div_lt_iff₀ (by linarith : (0 : ℝ) < 32 * x - 13),
      div_mul_eq_mul_div, lt_div_iff₀ hden2]
    nlinarith
  · unfold thrEACD
    rw [← hxdef, div_lt_iff₀ hden2]
    linarith

/-- Exact threshold arithmetic at `delta = 1`:
`thrDEAC 1 = 10 / 51 < 22 / 13 < 2`. -/
theorem thresholds_one : thrDEAC 1 = 10 / 51 ∧ (10 : ℝ) / 51 < 22 / 13 ∧ (22 : ℝ) / 13 < 2 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  unfold thrDEAC
  norm_num

/-- General proper nesting of initial intervals, with the left endpoint
itself as the explicit properness witness. -/
theorem ioo_zero_ssubset {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Set.Ioo 0 a ⊂ Set.Ioo 0 b := by
  constructor
  · intro c hc
    exact ⟨hc.1, lt_trans hc.2 hab⟩
  · intro hsub
    have hmem : a ∈ Set.Ioo 0 b := ⟨ha, hab⟩
    have := hsub hmem
    exact lt_irrefl a this.2

/-- Interval nesting for `delta ≥ 2`, with explicit witnesses
`thrDEAC delta` and `thrEACD delta` for properness. -/
theorem interval_nesting_ge_two {delta : ℕ} (hdelta : 2 ≤ delta) :
    Set.Ioo 0 (thrDEAC delta) ⊂ Set.Ioo 0 (thrEACD delta) ∧
    Set.Ioo 0 (thrEACD delta) ⊂ Set.Ioo 0 2 ∧
    (thrDEAC delta ∈ Set.Ioo 0 (thrEACD delta) ∧
      thrDEAC delta ∉ Set.Ioo 0 (thrDEAC delta)) ∧
    (thrEACD delta ∈ Set.Ioo 0 2 ∧ thrEACD delta ∉ Set.Ioo 0 (thrEACD delta)) := by
  obtain ⟨h0, h1, h2⟩ := thresholds_ge_two hdelta
  have hE0 : 0 < thrEACD delta := lt_trans h0 h1
  exact ⟨ioo_zero_ssubset h0 h1, ioo_zero_ssubset hE0 h2,
    ⟨⟨h0, h1⟩, fun h => lt_irrefl _ h.2⟩,
    ⟨⟨hE0, h2⟩, fun h => lt_irrefl _ h.2⟩⟩

/-- Interval nesting at `delta = 1`. -/
theorem interval_nesting_one :
    Set.Ioo 0 ((10 : ℝ) / 51) ⊂ Set.Ioo 0 (22 / 13) ∧
    Set.Ioo 0 ((22 : ℝ) / 13) ⊂ Set.Ioo 0 2 := by
  obtain ⟨_, h1, h2⟩ := thresholds_one
  exact ⟨ioo_zero_ssubset (by norm_num) h1,
    ioo_zero_ssubset (by norm_num) h2⟩

/-- Abstract-conditional five-set nesting chain for `delta ≥ 2`.
All paper identifications/inclusions are explicit hypotheses. -/
theorem nesting_chain_ge_two {delta : ℕ} (hdelta : 2 ≤ delta)
    (Wecda Wcdea Wdeac Weacd Wacde : Set ℝ)
    (hECDA : Wecda = ∅)
    (hCDEA_nonempty : Wcdea.Nonempty)
    (hCDEA_sub : Wcdea ⊆ Wdeac)
    (hCDEA_gap : ∃ c, c ∈ Wdeac ∧ c ∉ Wcdea)
    (hDEAC : Wdeac = Set.Ioo 0 (thrDEAC delta))
    (hEACD : Weacd = Set.Ioo 0 (thrEACD delta))
    (hACDE : Wacde = Set.Ioo 0 2) :
    Wecda ⊂ Wcdea ∧ Wcdea ⊂ Wdeac ∧ Wdeac ⊂ Weacd ∧ Weacd ⊂ Wacde := by
  obtain ⟨hI1, hI2, -, -⟩ := interval_nesting_ge_two hdelta
  refine ⟨?_, ⟨hCDEA_sub, ?_⟩, ?_, ?_⟩
  · rw [hECDA]
    exact Set.empty_ssubset.mpr hCDEA_nonempty
  · intro hsub
    obtain ⟨c, hcW, hcnot⟩ := hCDEA_gap
    exact hcnot (hsub hcW)
  · rw [hDEAC, hEACD]; exact hI1
  · rw [hEACD, hACDE]; exact hI2

/-- Abstract-conditional five-set nesting chain at `delta = 1`.
All paper identifications/inclusions, including the delta=1
CDEA/ECDA inclusions, are explicit hypotheses. -/
theorem nesting_chain_one
    (Wecda Wcdea Wdeac Weacd Wacde : Set ℝ)
    (hECDA : Wecda = ∅)
    (hCDEA_nonempty : Wcdea.Nonempty)
    (hCDEA_sub : Wcdea ⊆ Wdeac)
    (hCDEA_gap : ∃ c, c ∈ Wdeac ∧ c ∉ Wcdea)
    (hDEAC : Wdeac = Set.Ioo 0 ((10 : ℝ) / 51))
    (hEACD : Weacd = Set.Ioo 0 (22 / 13))
    (hACDE : Wacde = Set.Ioo 0 2) :
    Wecda ⊂ Wcdea ∧ Wcdea ⊂ Wdeac ∧ Wdeac ⊂ Weacd ∧ Weacd ⊂ Wacde := by
  obtain ⟨hI1, hI2⟩ := interval_nesting_one
  refine ⟨?_, ⟨hCDEA_sub, ?_⟩, ?_, ?_⟩
  · rw [hECDA]
    exact Set.empty_ssubset.mpr hCDEA_nonempty
  · intro hsub
    obtain ⟨c, hcW, hcnot⟩ := hCDEA_gap
    exact hcnot (hsub hcW)
  · rw [hDEAC, hEACD]; exact hI1
  · rw [hEACD, hACDE]; exact hI2

#print axioms thresholds_ge_two
#print axioms thresholds_one
#print axioms interval_nesting_ge_two
#print axioms nesting_chain_ge_two
#print axioms nesting_chain_one

end OrderNestingThresholds
