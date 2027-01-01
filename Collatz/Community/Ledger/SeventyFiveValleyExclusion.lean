import Mathlib
import Collatz.Community.Ledger.TwentyNineValleyExclusion
import Collatz.Community.Ledger.CycleDescentCount

/-!
# Integral cycle words with at most seventy-five odd-rise valleys, from a floor of `2^68`

The argument of `TwentyNineValleyExclusion` with the floor `2^68` as a hypothesis
(`CycleHeightGap.LowConverges (2 ^ 68)`: every `0 < n ≤ 2^68` reaches `1`; this range has been
verified by computer outside Lean, it is not certified in the ledger). It gives at least
seventy-six valleys (`seventysix_le_valleys`).

With `k` the period, `s` the exponent sum, `M` the minimal phase and `m ≤ 75` the number of
valleys:

* height: `k ≤ 5972502227066136 log M` (`TwentyNineValleys.valleys_height`, `height_const`);
* defect: `0 < s log 2 - k log 3 ≤ 150 / (M - 1)`;
* gap: `s log 2 - k log 3 ≥ 1/557876017193608241` for `k < 397560349370386783` (`gap_C`), the
  one-sided minimum of `LogTwoThreeGap.log_gap_ge` at the upper approximant
  `206745572560704147/130441933147714940` of `log₂ 3`.

For `k < 397560349370386783` the gap forces `M ≤ 150 * 557876017193608241 + 1 < 2^68`, against
the floor. For `k ≤ 10^20` the gap `10^-21` of `shape_gap_for_period_le` forces `M ≤ 2^78`,
hence `k < 397560349370386783` by the height bound. Larger `k` are closed by the finite
two-logarithm bridge below `2^334` and by `valley_count_ge_375` above.

Seventy-six is the limit of this argument at this floor. By `CycleDescents.descents_ge_of_valleys`
the bound transfers to the number of descents of a cycle: under the same hypothesis there is no
nontrivial `m`-cycle with `m ≤ 75`.
-/

namespace CollatzConjecture.SeventyFiveValleys

/-- `206745572560704147/130441933147714940` lies above `log₂ 3`. -/
theorem upper_C : 3 ^ 130441933147714940 < 2 ^ 206745572560704147 :=
  PowerCompare.pow_lt_pow_of_check (f := 72) (by decide +kernel)

/-- `423372672964960618/267118416222671843` lies below `log₂ 3`. -/
theorem lower_C : 2 ^ 423372672964960618 < 3 ^ 267118416222671843 :=
  PowerCompare.pow_lt_pow_of_check (f := 72) (by decide +kernel)

/-- For `0 < k < 397560349370386783`, a power `2^s` above `3^k` has
`s log 2 - k log 3 ≥ 1/557876017193608241`. -/
theorem gap_C {s k : ℕ} (hk : 0 < k) (hkC : k < 397560349370386783) (h3 : 3 ^ k < 2 ^ s) :
    1 / (557876017193608241:ℝ) ≤ (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 := by
  have h := LogTwoThreeGap.log_gap_ge (p := 206745572560704147) (q := 130441933147714940)
    (p' := 423372672964960618) (q' := 267118416222671843) (k := s) (e := k) (by norm_num)
    lower_C upper_C hk (by omega) h3
  push_cast at h
  have hbig := LogTwoThreeEnclosure.mul_log_gt LogTwoThreeGap.pow_upper_next
  push_cast at hbig
  have h2 := Real.log_two_gt_d9
  linarith only [h,hbig,h2]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- The height constant for seventy-five valleys. -/
theorem height_const : 2966 * ∑ i ∈ Finset.range 75, (1.585:ℝ)^i ≤
    1231 * 0.6931 * 5972502227066136 := by
  norm_num [Finset.sum_range_succ]

private theorem minimum_cap {s k M D : ℕ} (hM : 1 < M) (hD : 0 < D)
    (hgap : 1/(D:ℝ) ≤ (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3)
    (hval : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 ≤ 150/((M:ℝ)-1)) :
    M ≤ 150*D+1 := by
  have hMr : (0:ℝ) < (M:ℝ)-1 := by
    have hMr' : (1:ℝ) < M := by exact_mod_cast hM
    linarith
  have hc := (div_le_div_iff₀ (by exact_mod_cast hD) hMr).mp (hgap.trans hval)
  have hc' : (M:ℝ) ≤ 150*D+1 := by linarith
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

/-- The valley defect with at most seventy-five valleys, a minimum above `2^68` and the
seventy-five-valley height bound are inconsistent for every period below `2^334`. -/
theorem impossible_floor (k s M : ℕ) (hk : 0 < k) (hM : 2 ^ 68 < M)
    (hgeom : (k:ℝ) ≤ 5972502227066136*Real.log M)
    (h3 : 3 ^ k < 2 ^ s)
    (hval : (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 ≤ 150/((M:ℝ)-1))
    (hsmall : k < 2^334) : False := by
  have hM' : 295147905179352825856 < M := lt_of_eq_of_lt (by norm_num) hM
  have hM0 : 0<M := by omega
  have hM1 : 1<M := by omega
  have hpos : 0 < (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 :=
    sub_pos.mpr (LogTwoThreeEnclosure.mul_log_gt h3)
  have habs : |(s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3| =
      (s:ℝ)*Real.log 2-(k:ℝ)*Real.log 3 := abs_of_pos hpos
  by_cases ha : k < 397560349370386783
  · have hc := minimum_cap hM1 (by decide : 0<557876017193608241)
      (by exact_mod_cast gap_C hk ha h3) hval
    omega
  by_cases hd : k ≤ 10^20
  · have hgap := (ValleyDiophantine.shape_gap_for_period_le k s hk hd).le
    rw [habs] at hgap
    have hc := minimum_cap hM1 (by decide : 0<10^21)
      (by exact_mod_cast hgap) hval
    have hcap : M ≤ 2^78 := hc.trans (by decide +kernel)
    have h := dyadic_cap hM0 hcap (by norm_num) hgeom
    norm_num at h
    have hkr : (397560349370386783:ℝ)≤k := by exact_mod_cast (Nat.le_of_not_lt ha)
    linarith
  have hq : k < Logs23.qBr' := hsmall.trans_le (by decide +kernel)
  have hgap := Logs23.bridge_value_thm.trans (Logs23.bridge_gap_thm k s hk hq)
  push_cast at hgap
  rw [habs] at hgap
  have hc := minimum_cap hM1 (by decide : 0<10^101)
    (by exact_mod_cast hgap) hval
  have hcap : M ≤ 2^343 := hc.trans (by decide +kernel)
  have h := dyadic_cap hM0 hcap (by norm_num) hgeom
  norm_num at h
  have hkr : (10:ℝ)^20<k := by exact_mod_cast (Nat.lt_of_not_ge hd)
  linarith

end CollatzConjecture.SeventyFiveValleys

namespace CollatzConjecture.SeventyFiveValleys

open Finset BinaryAlphabet ValleyBlocks

/-- If every `0 < n ≤ 2^68` reaches `1`, every nontrivial positive integral cycle word has at
least seventy-six maximal nonempty cyclic runs of exponent one. -/
theorem seventysix_le_valleys (hlow : CycleHeightGap.LowConverges (2 ^ 68)) (w : List ℕ)
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 76 ≤ valleyCount w := by
  by_contra! hbad
  have hm : valleyCount w ≤ 75 := by omega
  by_cases hlarge : 2 ^ 334 ≤ w.length
  · have h := ValleyAnalytic.valley_count_ge_375 w ha hd hi hne hlarge
    omega
  obtain ⟨i, r, X, hmin, hM, h0, _, _, hones, hdiv, hstep⟩ :=
    actual_minimum_valleys w ha hd hi hne
  have hfloor := CyclePackingFrontier.nontrivial_phase_above hlow w ha hd hi hne i
  have hk := SuccessorPacking.nontrivial_length_ge_3631 w ha hd hi hne
  have hc := SuccessorPacking.nontrivial_one_density w ha hd hi hne
  rw [hones] at hc
  have hgeom := TwentyNineValleys.valleys_height (N := 75) (C := 5972502227066136) hm (by omega : 0 < phaseHeight w i)
    r X h0 hdiv hstep hc.le height_const
  obtain ⟨j, hminj, _, hdelta⟩ := actual_valley_defect w ha hd hi hne
  have hsame : phaseHeight w j = phaseHeight w i :=
    Nat.le_antisymm (hminj i) (hmin j)
  rw [hsame] at hdelta
  have hMR : (1 : ℝ) < phaseHeight w i := by exact_mod_cast hM
  have hden : 0 < ((phaseHeight w i : ℝ) - 1) := by linarith
  have hval : (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 ≤
      150 / ((phaseHeight w i : ℝ) - 1) := by
    have hmr : (valleyCount w : ℝ) ≤ 75 := by exact_mod_cast hm
    calc
      _ ≤ _ := hdelta
      _ ≤ 75 * (2 / ((phaseHeight w i : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right hmr (by positivity)
      _ = _ := by ring
  have hpow : (3 : ℝ) ^ w.length < 2 ^ w.sum := by exact_mod_cast sub_pos.mp hd
  have hpowN : 3 ^ w.length < 2 ^ w.sum := by exact_mod_cast hpow
  exact impossible_floor w.length w.sum (phaseHeight w i)
    (by omega) hfloor hgeom hpowN hval (Nat.lt_of_not_ge hlarge)

/-- Under the same floor, a positive integral cycle word with at most seventy-five valleys
has root one, with no bound on the period. -/
theorem root_one_of_at_most_seventyfive_valleys
    (hlow : CycleHeightGap.LowConverges (2 ^ 68)) (w : List ℕ)
    (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den = 1) (hm : valleyCount w ≤ 75) : cycleRoot w = 1 := by
  by_contra hne
  have h := seventysix_le_valleys hlow w ha hd hi hne
  omega

/-- Under the same floor, a shortcut cycle that avoids `1` has at least seventy-six descents:
there is no nontrivial `m`-cycle with `m ≤ 75`. -/
theorem seventysix_le_descents (hlow : CycleHeightGap.LowConverges (2 ^ 68)) {n k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (hc : shortcutStep^[k] n = n)
    (h1 : ∀ i < k, shortcutStep^[i] n ≠ 1) : 76 ≤ CycleDescents.descents k n :=
  CycleDescents.descents_ge_of_valleys_of_cycle hn hk hc h1
    (fun w ha hd hi hne => seventysix_le_valleys hlow w ha hd hi hne)

end CollatzConjecture.SeventyFiveValleys
