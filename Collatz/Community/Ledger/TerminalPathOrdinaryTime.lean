import Collatz.Ledger.MazurPredecessorDensity

/-!
# Ordinary time and valuation weight along terminal paths

The header names `Collatz.Ledger.MazurPredecessorDensity` only as a route to
`Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricTerminalDepthShiftOrdinaryClock` and
`Erdos1135.Tao.Syracuse.OffsetInjectivity`, both in its closure: community modules may depend
directly on `Mathlib`, `Collatz.*` and `Challenge` and nothing else.

Part lean-4c08be7bb0b4, from n-8d1e263b24 link (iii). It asked for a proof of
`weight ≤ C (depth + 1)` for `fullTerminalPath` from the history floor 4096, or else for the exact
missing hypothesis.

* `weight_log_lower`, `weight_log_upper`: for an odd `M` with Syracuse floor `R` before step `n`,
  `n log 3 + log (M / Sⁿ M) ≤ W log 2 ≤ n log (3 + 1/R) + log (M / Sⁿ M)`.
  The lower bound is new; the upper bound restates the ledger's `rawTime_mul_logTwo_le_of_history_floor`.
* `weight_le_of_log_ratio` and `log_ratio_le_of_weight` together give the exact missing hypothesis:
  the weight is `O(depth + 1)` iff `log source - log terminal` is `O(depth + 1)`.
* `weight_unbounded_at_depth_one`: a floor alone does not bound the weight. For every `j` there is
  a depth-one path with every orbit point `≥ 4096` and weight `2 (j + 1)`.
* `path_collatz_iterate_eq`: along an `NDGeom2RootSideSyracusePath`, ordinary `collatzStep` time is
  `depth + weight` (from `Tao.collatz_iterate_syracuseValuationTime`).
* `fullTerminalPath_weight_le_of_log_ratio`, `fullTerminalPath_log_ratio_le_of_weight`: the
  two-sided criterion on the counted terminal paths, using `fullTerminalPath_history_floor_4096`.
* `fullGoodCoreTerminalPath_ordinaryTime_le_log_source`: under the hypotheses of
  `fullGoodCoreTerminalPath_depth_add_one_le_log_source_of_width_budget`, the ordinary time from
  source to root is `≤ (κ (log 2 + log (12289/4096)) + 1) / log 2 · log source`. This bypasses
  the weight bound and `n(X)`.
* `fullGoodCoreTerminalPath_reaches_within`: if the root reaches `a` in `t₀` steps, the source
  reaches `a` within `C log source + t₀` steps.
-/

namespace CollatzConjecture.TerminalPathOrdinaryTime

open Erdos1135 Erdos1135.ND.PositiveDensity
open Erdos1135.ND.PositiveDensity.NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

noncomputable section

/-! ## Two-sided weight bounds for one orbit -/

/-- Each Syracuse step has `2^a S(x) = 3x + 1 ≥ 3x`, so `3ⁿ M ≤ 2^W Sⁿ(M)`. -/
theorem three_pow_mul_le_two_pow_weight_mul (n M : ℕ) (hM : Odd M) :
    3 ^ n * M ≤
      2 ^ Tao.taoTupleWeight (Tao.syracuseValuationPNatList n M hM) * (Tao.syracuse^[n]) M := by
  induction n generalizing M with
  | zero => simp [Tao.syracuseValuationPNatList, Tao.taoTupleWeight]
  | succ n ih =>
      let a := Tao.syracuseExponent M
      let W := Tao.taoTupleWeight
        (Tao.syracuseValuationPNatList n (Tao.syracuse M) (Tao.syracuse_odd M))
      have htail := ih (Tao.syracuse M) (Tao.syracuse_odd M)
      have hid : 2 ^ a * Tao.syracuse M = 3 * M + 1 :=
        Tao.two_pow_syracuseExponent_mul_syracuse M
      simp only [Tao.syracuseValuationPNatList, Tao.taoTupleWeight,
        Function.iterate_succ_apply]
      change 3 ^ (n + 1) * M ≤ 2 ^ (a + W) * (Tao.syracuse^[n]) (Tao.syracuse M)
      calc 3 ^ (n + 1) * M ≤ 3 ^ n * (3 * M + 1) := by
              rw [pow_succ, mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ a * (3 ^ n * Tao.syracuse M) := by rw [← hid]; ring
        _ ≤ 2 ^ a * (2 ^ W * (Tao.syracuse^[n]) (Tao.syracuse M)) :=
              Nat.mul_le_mul_left _ htail
        _ = _ := by rw [pow_add]; ring

theorem weight_log_lower (n M : ℕ) (hM : Odd M) :
    (n : ℝ) * Real.log 3 + Real.log M - Real.log ((Tao.syracuse^[n]) M) ≤
      (Tao.taoTupleWeight (Tao.syracuseValuationPNatList n M hM) : ℝ) * Real.log 2 := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM.pos
  have hT : (0 : ℝ) < (Tao.syracuse^[n]) M := by
    exact_mod_cast (Tao.syracuse_iterate_odd n M hM).pos
  have hR : (3 : ℝ) ^ n * M ≤
      (2 : ℝ) ^ Tao.taoTupleWeight (Tao.syracuseValuationPNatList n M hM) *
        ((Tao.syracuse^[n]) M : ℝ) := by
    exact_mod_cast three_pow_mul_le_two_pow_weight_mul n M hM
  have hl := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) hMpos.ne', Real.log_mul (by positivity) hT.ne',
    Real.log_pow, Real.log_pow] at hl
  linarith

theorem weight_log_upper (R : ℕ) (hR : 0 < R) (n M : ℕ) (hM : Odd M)
    (hfloor : ∀ j < n, R ≤ (Tao.syracuse^[j]) M) :
    (Tao.taoTupleWeight (Tao.syracuseValuationPNatList n M hM) : ℝ) * Real.log 2 ≤
      (n : ℝ) * Real.log (3 + 1 / (R : ℝ)) + Real.log M - Real.log ((Tao.syracuse^[n]) M) := by
  have h := rawTime_mul_logTwo_le_of_history_floor R hR n M hM hfloor
  push_cast at h
  linarith

/-- Sufficiency: a linear bound on `log (source / terminal)` gives a linear weight bound. -/
theorem weight_le_of_log_ratio (R : ℕ) (hR : 0 < R) (n M : ℕ) (hM : Odd M)
    (hfloor : ∀ j < n, R ≤ (Tao.syracuse^[j]) M) {D : ℝ}
    (hD : Real.log M - Real.log ((Tao.syracuse^[n]) M) ≤ D * (n + 1)) :
    (Tao.taoTupleWeight (Tao.syracuseValuationPNatList n M hM) : ℝ) ≤
      (Real.log (3 + 1 / (R : ℝ)) + D) / Real.log 2 * (n + 1) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr : 0 ≤ Real.log (3 + 1 / (R : ℝ)) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ 1 / (R : ℝ) := by positivity
    linarith
  have hu := weight_log_upper R hR n M hM hfloor
  have hn : (n : ℝ) * Real.log (3 + 1 / (R : ℝ)) ≤
      ((n : ℝ) + 1) * Real.log (3 + 1 / (R : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hr
  rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
  linarith

/-- Necessity: a linear weight bound forces a linear bound on `log (source / terminal)`. -/
theorem log_ratio_le_of_weight (n M : ℕ) (hM : Odd M) {C : ℝ}
    (hC : (Tao.taoTupleWeight (Tao.syracuseValuationPNatList n M hM) : ℝ) ≤ C * (n + 1)) :
    Real.log M - Real.log ((Tao.syracuse^[n]) M) ≤ C * Real.log 2 * (n + 1) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlo := weight_log_lower n M hM
  have hmul := mul_le_mul_of_nonneg_right hC hl2.le
  have hn3 : 0 ≤ (n : ℝ) * Real.log 3 := mul_nonneg (Nat.cast_nonneg _) hl3
  linarith

/-- A floor alone does not bound the weight linearly in depth. `M = (4^(j+1) 4099 - 1)/3` is odd,
its orbit `M, 4099` stays `≥ 4096`, and its single Syracuse step has valuation `2 (j + 1)`. -/
theorem weight_unbounded_at_depth_one (j : ℕ) :
    ∃ M : ℕ, ∃ hM : Odd M, (∀ i ≤ 1, 4096 ≤ (Tao.syracuse^[i]) M) ∧
      Tao.taoTupleWeight (Tao.syracuseValuationPNatList 1 M hM) = 2 * (j + 1) := by
  obtain ⟨X, hXdef⟩ : ∃ X, X = 4 ^ j := ⟨_, rfl⟩
  have hX : X % 3 = 1 := by rw [hXdef, Nat.pow_mod]; norm_num
  have hX1 : 1 ≤ X := hXdef ▸ Nat.one_le_pow _ _ (by norm_num)
  have hpow : (2 : ℕ) ^ (2 * (j + 1)) = 4 * X := by rw [hXdef, pow_mul]; ring
  obtain ⟨M, hMdef⟩ : ∃ M, M = (16396 * X - 1) / 3 := ⟨_, rfl⟩
  have h3M : 3 * M + 1 = 16396 * X := by omega
  have hMo : Odd M := Nat.odd_iff.mpr (by omega)
  have hid := Tao.two_pow_syracuseExponent_mul_syracuse M
  rw [h3M, show 16396 * X = 2 ^ (2 * (j + 1)) * 4099 by rw [hpow]; ring] at hid
  obtain ⟨he, hs⟩ := Tao.two_pow_mul_odd_cancel (Tao.syracuse_odd M) ⟨2049, by norm_num⟩ hid
  refine ⟨M, hMo, ?_, ?_⟩
  · intro i hi
    interval_cases i
    · simp only [Function.iterate_zero, id_eq]; omega
    · simp only [Function.iterate_one]; omega
  · simp only [Tao.syracuseValuationPNatList, Tao.taoTupleWeight, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, PNat.mk_coe]
    exact he

/-! ## Syracuse paths -/

section Path

variable {source terminal : ℕ}

/-- Ordinary time along a Syracuse path is `depth + weight`. -/
theorem path_collatz_iterate_eq (p : NDGeom2RootSideSyracusePath source terminal) :
    Erdos1135.collatzStep^[p.depth + Tao.taoTupleWeight p.word] source = terminal := by
  rw [← p.valuation_eq, Tao.collatz_iterate_syracuseValuationTime, p.terminal_eq]

theorem path_weight_log_upper (p : NDGeom2RootSideSyracusePath source terminal)
    (R : ℕ) (hR : 0 < R) (hfloor : ∀ j < p.depth, R ≤ (Tao.syracuse^[j]) source) :
    (Tao.taoTupleWeight p.word : ℝ) * Real.log 2 ≤
      (p.depth : ℝ) * Real.log (3 + 1 / (R : ℝ)) + Real.log source - Real.log terminal := by
  have h := weight_log_upper R hR p.depth source p.sourceOdd hfloor
  rwa [p.valuation_eq, p.terminal_eq] at h

theorem path_weight_log_lower (p : NDGeom2RootSideSyracusePath source terminal) :
    (p.depth : ℝ) * Real.log 3 + Real.log source - Real.log terminal ≤
      (Tao.taoTupleWeight p.word : ℝ) * Real.log 2 := by
  have h := weight_log_lower p.depth source p.sourceOdd
  rwa [p.valuation_eq, p.terminal_eq] at h

end Path

/-! ## Counted terminal paths -/

private theorem three_add_inv_4096 : (3 + 1 / ((4096 : ℕ) : ℝ)) = 12289 / 4096 := by norm_num

/-- Sufficiency on `fullTerminalPath`: a linear bound on `log source - log root` gives a linear
weight bound. -/
theorem fullTerminalPath_weight_le_of_log_ratio
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K) {D : ℝ}
    (hD : Real.log (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) -
        Real.log (U.state.root (fullTerminalAncestor z) : ℝ) ≤
      D * ((U.fullTerminalPath cap n shift K z).depth + 1)) :
    (Tao.taoTupleWeight (U.fullTerminalPath cap n shift K z).word : ℝ) ≤
      (Real.log (12289 / 4096 : ℝ) + D) / Real.log 2 *
        ((U.fullTerminalPath cap n shift K z).depth + 1) := by
  let p := U.fullTerminalPath cap n shift K z
  have h := weight_le_of_log_ratio 4096 (by norm_num) p.depth _ p.sourceOdd
    (fun j hj => U.fullTerminalPath_history_floor_4096 cap n shift K z j hj.le)
    (D := D) (by rw [p.terminal_eq]; exact hD)
  rw [p.valuation_eq, three_add_inv_4096] at h
  exact h

/-- Necessity on `fullTerminalPath`: a linear weight bound forces a linear bound on
`log source - log root`. -/
theorem fullTerminalPath_log_ratio_le_of_weight
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K) {C : ℝ}
    (hC : (Tao.taoTupleWeight (U.fullTerminalPath cap n shift K z).word : ℝ) ≤
      C * ((U.fullTerminalPath cap n shift K z).depth + 1)) :
    Real.log (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) -
        Real.log (U.state.root (fullTerminalAncestor z) : ℝ) ≤
      C * Real.log 2 * ((U.fullTerminalPath cap n shift K z).depth + 1) := by
  let p := U.fullTerminalPath cap n shift K z
  have h := log_ratio_le_of_weight p.depth _ p.sourceOdd (C := C) (by rw [p.valuation_eq]; exact hC)
  rwa [p.terminal_eq] at h

/-- **Ordinary time is logarithmic in the source** for good-core terminal paths under the width
budget. This bypasses both the weight bound and `n(X)`. -/
theorem fullGoodCoreTerminalPath_ordinaryTime_le_log_source
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (hb : 32 ^ 5 ≤ U.floor) (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K)
    (hc : U.forwardCore cap ndRootCoreWidth n
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
    (hgood : ndTerminalDepthShiftGood (U.forwardIterate cap n).floor
      (shift (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z))
    {r kappa : ℝ} (hr : 0 ≤ r)
    (hwidth : (U.coreWidthSum cap ndRootCoreWidth n : ℝ) ≤
      r * U.fullClockFloorSum cap n)
    (hcoefficient : r * Real.log (4 / 3 : ℝ) + 219 / 250000 ≤
      (kappa * (2 * Real.log 2 - Real.log (12289 / 4096 : ℝ)) - 1) * (2569 / 9000)) :
    (((U.fullTerminalPath cap n shift K z).depth +
        Tao.taoTupleWeight (U.fullTerminalPath cap n shift K z).word : ℕ) : ℝ) ≤
      (kappa * (Real.log 2 + Real.log (12289 / 4096 : ℝ)) + 1) / Real.log 2 *
        Real.log (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) := by
  have hd := U.fullGoodCoreTerminalPath_depth_add_one_le_log_source_of_width_budget hb cap n
    shift K z hc hgood hr hwidth hcoefficient
  let p := U.fullTerminalPath cap n shift K z
  have hu := path_weight_log_upper p 4096 (by norm_num)
    (fun j hj => U.fullTerminalPath_history_floor_4096 cap n shift K z j hj.le)
  rw [three_add_inv_4096] at hu
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh : 0 ≤ Real.log (12289 / 4096 : ℝ) := Real.log_nonneg (by norm_num)
  have hroot : 0 ≤ Real.log (U.state.root (fullTerminalAncestor z) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (U.state.root_odd (fullTerminalAncestor z)).pos)
  change (((p.depth + 1 : ℕ) : ℝ)) ≤ _ at hd
  push_cast at hd ⊢
  have hLh : 0 ≤ Real.log 2 + Real.log (12289 / 4096 : ℝ) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hd hLh
  have hdLh : (p.depth : ℝ) * (Real.log 2 + Real.log (12289 / 4096 : ℝ)) ≤
      ((p.depth : ℝ) + 1) * (Real.log 2 + Real.log (12289 / 4096 : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) hLh
  rw [div_mul_eq_mul_div, le_div_iff₀ hL]
  linarith

/-- **Time transfer**: if the root reaches `a` in `t₀` ordinary steps, the source reaches `a`
within `C log source + t₀` steps, with `C = (κ (log 2 + log (12289/4096)) + 1) / log 2`. -/
theorem fullGoodCoreTerminalPath_reaches_within
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (hb : 32 ^ 5 ≤ U.floor) (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K)
    (hc : U.forwardCore cap ndRootCoreWidth n
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
    (hgood : ndTerminalDepthShiftGood (U.forwardIterate cap n).floor
      (shift (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z))
    {r kappa : ℝ} (hr : 0 ≤ r)
    (hwidth : (U.coreWidthSum cap ndRootCoreWidth n : ℝ) ≤
      r * U.fullClockFloorSum cap n)
    (hcoefficient : r * Real.log (4 / 3 : ℝ) + 219 / 250000 ≤
      (kappa * (2 * Real.log 2 - Real.log (12289 / 4096 : ℝ)) - 1) * (2569 / 9000))
    {a t₀ : ℕ}
    (hroot : Erdos1135.collatzStep^[t₀] (U.state.root (fullTerminalAncestor z)) = a) :
    ∃ t : ℕ, (t : ℝ) ≤
        (kappa * (Real.log 2 + Real.log (12289 / 4096 : ℝ)) + 1) / Real.log 2 *
          Real.log (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) + t₀ ∧
      Erdos1135.collatzStep^[t] (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) =
        a := by
  let p := U.fullTerminalPath cap n shift K z
  refine ⟨t₀ + (p.depth + Tao.taoTupleWeight p.word), ?_, ?_⟩
  · have h := fullGoodCoreTerminalPath_ordinaryTime_le_log_source U hb cap n shift K z hc hgood
      hr hwidth hcoefficient
    push_cast at h ⊢
    linarith
  · rw [Function.iterate_add_apply, path_collatz_iterate_eq p, hroot]

end

#print axioms three_pow_mul_le_two_pow_weight_mul
#print axioms weight_log_lower
#print axioms weight_log_upper
#print axioms weight_le_of_log_ratio
#print axioms log_ratio_le_of_weight
#print axioms weight_unbounded_at_depth_one
#print axioms path_collatz_iterate_eq
#print axioms path_weight_log_upper
#print axioms path_weight_log_lower
#print axioms fullTerminalPath_weight_le_of_log_ratio
#print axioms fullTerminalPath_log_ratio_le_of_weight
#print axioms fullGoodCoreTerminalPath_ordinaryTime_le_log_source
#print axioms fullGoodCoreTerminalPath_reaches_within

end CollatzConjecture.TerminalPathOrdinaryTime
