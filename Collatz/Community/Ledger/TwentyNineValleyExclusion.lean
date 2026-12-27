import Mathlib
import Collatz.Community.Ledger.IntegralCycleObstructions
import Collatz.Community.Ledger.CyclePackingFrontier
import Collatz.Community.Ledger.LogTwoThreeGap

/-!
# Integral cycle words with at most twenty-nine odd-rise valleys, from a floor of `2^33`

`ThirteenValleyExclusion` shows that a nontrivial positive integral cycle word has at least
fourteen valleys (maximal cyclic runs of exponent one), using the kernel-certified phase floor
`1500000`. The same argument is run here with the floor `2^33` as a hypothesis
(`CycleHeightGap.LowConverges (2 ^ 33)`: every `0 < n ≤ 2^33` reaches `1`) and gives at least
thirty valleys (`thirty_le_valleys`).

The three ingredients, with `k` the period, `s` the exponent sum, `M` the minimal phase and
`m ≤ 29` the number of valleys:

* height: `k ≤ 3756725 log M` (`valleys_height`, stated for any number of valleys);
* defect: `0 < s log 2 - k log 3 ≤ 2 m / (M - 1) ≤ 58 / (M - 1)` (`ValleyBlocks.actual_valley_defect`);
* gaps: `s log 2 - k log 3 ≥ 1/114497707` for `k < 118212940` (`gap_A`) and `≥ 1/558942002`
  for `k < 397573379` (`gap_B`). These are the exact one-sided minima of
  `LogTwoThreeGap.log_gap_ge` at the upper approximants `102225496/64497107` and
  `272500658/171928773` of `log₂ 3`, evaluated with `LogTwoThreeEnclosure`.

For `k < 118212940` the first gap forces `M ≤ 58 * 114497707 + 1 < 2^33`, against the floor.
For `k < 397573379` the second gap forces `M < 2^35`, hence `k < 118212940` by the height bound.
Larger `k` are closed as in `ThirteenValleyExclusion`: by `shape_gap_for_period_le` up to
`10^20`, by the finite two-logarithm bridge below `2^334`, and by `valley_count_ge_375` above.

Thirty is the limit of this argument at this floor: with thirty valleys the height bound
`k ≤ 5954413 log M` no longer contradicts the second range. The valley count is the one of
`ValleyBlocks.valleyCount`; it is not identified with the number of local minima of the
shortcut map used in the literature on `m`-cycles.
-/

namespace CollatzConjecture.TwentyNineValleys

open Finset ValleyAnalytic

/-- At most `N` valleys give `k ≤ C log M`, for any `C` with
`2966 * (1 + 1.585 + ⋯ + 1.585^(N-1)) ≤ 1231 * 0.6931 * C`. -/
theorem valleys_height {k M m N : ℕ} {C : ℝ} (hm : m ≤ N) (hM : 0 < M)
    (r X : ℕ → ℕ) (hX : X 0 = M)
    (hdiv : ∀ i < m, 2^(r i+1) ≤ X i+1)
    (hstep : ∀ i < m,
      (X (i+1):ℝ)+1 ≤ (3/2:ℝ)^r i*((X i:ℝ)+1))
    (hones : 1231*k ≤ 2966 * ∑ i ∈ range m, r i)
    (hC : 2966 * ∑ i ∈ range N, (1.585:ℝ)^i ≤ 1231 * 0.6931 * C) :
    (k:ℝ) ≤ C*Real.log M := by
  have hu := sum_ascents_le m r X hdiv hstep
  rw [hX] at hu
  have hMR : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hlog : budget M ≤ Real.log M := Real.log_le_log (by positivity) (by
    change ((M:ℝ)+1)/2 ≤ _
    linarith)
  have hα : ValleyAnalytic.slope ≤ (1.585:ℝ) := by
    unfold ValleyAnalytic.slope
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
    linarith [Real.log_two_gt_d9,Real.log_three_lt_d9]
  have hsum : ∑ i ∈ range m, ValleyAnalytic.slope^i ≤
      ∑ i ∈ range N, (1.585:ℝ)^i := by
    calc
      _ ≤ ∑ i ∈ range m, (1.585:ℝ)^i :=
        sum_le_sum (fun i _ => pow_le_pow_left₀ slope_pos.le hα i)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hm)
        (by intros; positivity)
  have hn := hu.trans (mul_le_mul_of_nonneg_left hlog
    (sum_nonneg (fun i _ => pow_nonneg slope_pos.le i)))
  have hn' := hn.trans (mul_le_mul_of_nonneg_right hsum (Real.log_nonneg hMR))
  have hC' := mul_le_mul_of_nonneg_right hC (Real.log_nonneg hMR)
  have hCk : (1231:ℝ)*k ≤ 2966 * ∑ i ∈ range m, (r i : ℝ) := by
    exact_mod_cast hones
  have hr : (0:ℝ) ≤ ∑ i ∈ range m, (r i:ℝ) := by positivity
  have hh := mul_le_mul_of_nonneg_left
    (show (0.6931:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) hr
  linarith only [hCk,hh,hn',hC']

end CollatzConjecture.TwentyNineValleys

namespace CollatzConjecture.TwentyNineValleys

/-- `102225496/64497107` lies above `log₂ 3`. -/
theorem upper_A : 3 ^ 64497107 < 2 ^ 102225496 :=
  PowerCompare.pow_lt_pow_of_check (f := 72) (by decide +kernel)

/-- `85137581/53715833` lies below `log₂ 3`. -/
theorem lower_A : 2 ^ 85137581 < 3 ^ 53715833 :=
  PowerCompare.pow_lt_pow_of_check (f := 72) (by decide +kernel)

/-- `272500658/171928773` lies above `log₂ 3`. -/
theorem upper_B : 3 ^ 171928773 < 2 ^ 272500658 :=
  PowerCompare.pow_lt_pow_of_check (f := 72) (by decide +kernel)

/-- `357638239/225644606` lies below `log₂ 3`. -/
theorem lower_B : 2 ^ 357638239 < 3 ^ 225644606 :=
  PowerCompare.pow_lt_pow_of_check (f := 72) (by decide +kernel)

/-- For `0 < k < 118212940`, a power `2^s` above `3^k` has
`s log 2 - k log 3 ≥ 1/114497707`. -/
theorem gap_A {s k : ℕ} (hk : 0 < k) (hkA : k < 118212940) (h3 : 3 ^ k < 2 ^ s) :
    1 / (114497707:ℝ) ≤ (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 := by
  have h := LogTwoThreeGap.log_gap_ge (p := 102225496) (q := 64497107) (p' := 85137581)
    (q' := 53715833) (k := s) (e := k) (by norm_num) lower_A upper_A hk (by omega) h3
  push_cast at h
  have hbig := LogTwoThreeEnclosure.mul_log_gt LogTwoThreeEnclosure.pow_upper
  push_cast at hbig
  have h2 := Real.log_two_gt_d9
  linarith only [h,hbig,h2]

/-- For `0 < k < 397573379`, a power `2^s` above `3^k` has
`s log 2 - k log 3 ≥ 1/558942002`. -/
theorem gap_B {s k : ℕ} (hk : 0 < k) (hkB : k < 397573379) (h3 : 3 ^ k < 2 ^ s) :
    1 / (558942002:ℝ) ≤ (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 := by
  have h := LogTwoThreeGap.log_gap_ge (p := 272500658) (q := 171928773) (p' := 357638239)
    (q' := 225644606) (k := s) (e := k) (by norm_num) lower_B upper_B hk (by omega) h3
  push_cast at h
  have hbig := LogTwoThreeEnclosure.mul_log_gt LogTwoThreeEnclosure.pow_upper
  push_cast at hbig
  have h2 := Real.log_two_gt_d9
  linarith only [h,hbig,h2]

private theorem minimum_cap {s k M D : ℕ} (hM : 1 < M) (hD : 0 < D)
    (hgap : 1/(D:ℝ) ≤ (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hval : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 ≤ 58/((M:ℝ)-1)) :
    M ≤ 58*D+1 := by
  have hMr : (0:ℝ) < (M:ℝ)-1 := by
    have hMr' : (1:ℝ) < M := by exact_mod_cast hM
    linarith
  have hc := (div_le_div_iff₀ (by exact_mod_cast hD) hMr).mp (hgap.trans hval)
  have hc' : (M:ℝ) ≤ 58*D+1 := by linarith
  exact_mod_cast hc'

private theorem dyadic_cap {k M b : ℕ} {C : ℝ} (hM : 0<M) (hcap : M ≤ 2^b)
    (hC : 0 ≤ C) (hgeo : (k:ℝ) ≤ C*Real.log M) :
    (k:ℝ) ≤ C*((b:ℝ)*0.694) := by
  have hMR : (0:ℝ) < M := by exact_mod_cast hM
  have hl := Real.log_le_log hMR (show (M:ℝ)≤2^b by exact_mod_cast hcap)
  rw [Real.log_pow] at hl
  have h2 : Real.log 2 ≤ 0.694 := by linarith [Real.log_two_lt_d9]
  have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) b)
  exact hgeo.trans (mul_le_mul_of_nonneg_left (hl.trans h3) hC)

/-- The valley defect with at most twenty-nine valleys, a minimum above `2^33` and the
twenty-nine-valley height bound are inconsistent for every period below `2^334`. -/
theorem impossible_floor (k s M : ℕ) (hk : 0 < k) (hM : 2 ^ 33 < M)
    (hgeom : (k:ℝ) ≤ 3756725*Real.log M)
    (h3 : 3 ^ k < 2 ^ s)
    (hval : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 ≤ 58/((M:ℝ)-1))
    (hsmall : k < 2^334) : False := by
  have hM' : 8589934592 < M := lt_of_eq_of_lt (by norm_num) hM
  have hM0 : 0<M := by omega
  have hM1 : 1<M := by omega
  have hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 :=
    sub_pos.mpr (LogTwoThreeEnclosure.mul_log_gt h3)
  have habs : |(s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3| =
      (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 := abs_of_pos hpos
  by_cases ha : k < 118212940
  · have hc := minimum_cap hM1 (by decide : 0<114497707)
      (by exact_mod_cast gap_A hk ha h3) hval
    omega
  by_cases hb : k < 397573379
  · have hc := minimum_cap hM1 (by decide : 0<558942002)
      (by exact_mod_cast gap_B hk hb h3) hval
    have hcap : M ≤ 2^35 := hc.trans (by norm_num)
    have h := dyadic_cap hM0 hcap (by norm_num) hgeom
    norm_num at h
    have hkr : (118212940:ℝ)≤k := by exact_mod_cast (Nat.le_of_not_lt ha)
    linarith
  by_cases hd : k ≤ 10^20
  · have hgap := (ValleyDiophantine.shape_gap_for_period_le k s hk hd).le
    rw [habs] at hgap
    have hc := minimum_cap hM1 (by decide : 0<10^21)
      (by exact_mod_cast hgap) hval
    have hcap : M ≤ 2^76 := hc.trans (by decide +kernel)
    have h := dyadic_cap hM0 hcap (by norm_num) hgeom
    norm_num at h
    have hkr : (397573379:ℝ)≤k := by exact_mod_cast (Nat.le_of_not_lt hb)
    linarith
  have hq : k < Logs23.qBr' := hsmall.trans_le (by decide +kernel)
  have hgap := Logs23.bridge_value_thm.trans (Logs23.bridge_gap_thm k s hk hq)
  push_cast at hgap
  rw [habs] at hgap
  have hc := minimum_cap hM1 (by decide : 0<10^101)
    (by exact_mod_cast hgap) hval
  have hcap : M ≤ 2^342 := hc.trans (by decide +kernel)
  have h := dyadic_cap hM0 hcap (by norm_num) hgeom
  norm_num at h
  have hkr : (10:ℝ)^20<k := by exact_mod_cast (Nat.lt_of_not_ge hd)
  linarith

end CollatzConjecture.TwentyNineValleys

namespace CollatzConjecture.TwentyNineValleys

open Finset BinaryAlphabet ValleyBlocks

/-- If every `0 < n ≤ 2^33` reaches `1`, every nontrivial positive integral cycle word has at
least thirty maximal nonempty cyclic runs of exponent one. -/
theorem thirty_le_valleys (hlow : CycleHeightGap.LowConverges (2 ^ 33)) (w : List ℕ)
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 30 ≤ valleyCount w := by
  by_contra! hbad
  have hm : valleyCount w ≤ 29 := by omega
  by_cases hlarge : 2 ^ 334 ≤ w.length
  · have h := ValleyAnalytic.valley_count_ge_375 w ha hd hi hne hlarge
    omega
  obtain ⟨i, r, X, hmin, hM, h0, _, _, hones, hdiv, hstep⟩ :=
    actual_minimum_valleys w ha hd hi hne
  have hfloor := CyclePackingFrontier.nontrivial_phase_above hlow w ha hd hi hne i
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hne
  have hc := SuccessorPacking.nontrivial_one_density w ha hd hi hne
  rw [hones] at hc
  have hgeom := valleys_height (N := 29) (C := 3756725) hm (by omega : 0 < phaseHeight w i)
    r X h0 hdiv hstep hc.le (by norm_num [Finset.sum_range_succ])
  obtain ⟨j, hminj, _, hdelta⟩ := actual_valley_defect w ha hd hi hne
  have hsame : phaseHeight w j = phaseHeight w i :=
    Nat.le_antisymm (hminj i) (hmin j)
  rw [hsame] at hdelta
  have hMR : (1 : ℝ) < phaseHeight w i := by exact_mod_cast hM
  have hden : 0 < ((phaseHeight w i : ℝ) - 1) := by linarith
  have hval : (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 ≤
      58 / ((phaseHeight w i : ℝ) - 1) := by
    have hmr : (valleyCount w : ℝ) ≤ 29 := by exact_mod_cast hm
    calc
      _ ≤ _ := hdelta
      _ ≤ 29 * (2 / ((phaseHeight w i : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right hmr (by positivity)
      _ = _ := by ring
  have hpow : (3 : ℝ) ^ w.length < 2 ^ w.sum := by exact_mod_cast sub_pos.mp hd
  have hpowN : 3 ^ w.length < 2 ^ w.sum := by exact_mod_cast hpow
  exact impossible_floor w.length w.sum (phaseHeight w i)
    (by omega) hfloor hgeom hpowN hval (Nat.lt_of_not_ge hlarge)

/-- Under the same floor, a positive integral cycle word with at most twenty-nine valleys
has root one, with no bound on the period. -/
theorem root_one_of_at_most_twentynine_valleys
    (hlow : CycleHeightGap.LowConverges (2 ^ 33)) (w : List ℕ)
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hm : valleyCount w ≤ 29) : cycleRoot w = 1 := by
  by_contra hne
  have h := thirty_le_valleys hlow w ha hd hi hne
  omega

end CollatzConjecture.TwentyNineValleys
