import Mathlib
import Collatz.Community.Ledger.CycleComplexityAllLambda
import Collatz.Community.Ledger.CycleOddProduct
import Collatz.Community.Ledger.CycleOddDistinct
import Collatz.Community.Ledger.OddReciprocalLog

/-!
# The all-`K` cycle complexity corollary under Rhin, without `hlam`

`CycleComplexityRhin.blockComplexity_gt_of_rhin` (paper source n-d0ae4bd635, Corollary 3; see the
erratum there on the source of the core bound) assumes `hlam : 2^S < 2·3^K`, used only to get
`λ < 1` in `mu_lt_muStar`. This file removes it, keeping `PeriodicRank.RhinTwoLogBound` as the
explicit hypothesis and the same conclusion and threshold.

The repair of the `λ` bound is Dingus176's (an auditor for @mali; `work/d176-audit/AUDIT.md`): the
`K` odd terms of a cycle are distinct odd integers `≥ m`, so
`Λ = S log 2 - K log 3 = ∑ log(1 + 1/(3x_i)) ≤ (1/3)(1/m + (1/2) log((m + 2(K-1))/m))`
(`CycleOddProduct.lam_le_sum`, `CycleOddDistinct.sum_odd_le`, `OddReciprocalLog.sum_inv_le_log`).
Then `μ < μ*(K)` for every cycle: if `K ≤ m` then `Λ ≤ 1/3 + (log 3)/6 < log 2`, and with
`log₂ m < μ*(K) - 1` (`CycleComplexityAllLambda.logb_lt_muStar`, Rhin) this gives the claim; if
`m < K` then `log m < log K` and `Λ ≤ 1/3 + (log 3 + log K)/6`, far below `μ*(K) log 2`.

* `lam_le_ladder`: the `Λ` bound above, on a cycle of least period `S` at its minimum.
* `mu_lt_muStar_of_prim`: `μ < μ*(K)` with no `hlam`.
* `blockComplexity_gt_of_rhin_of_prim`: Corollary 3 of `CycleComplexityRhin` without `hlam`.

Collatz is not proved and `noNontrivialCycle` is not discharged.
-/

namespace CollatzConjecture.CycleComplexityNoLam

open CycleBlockArithmetic BinaryAlphabet BinaryRounded CycleLevelSandwich CycleComplexityRhin

/-- **`Λ` on a cycle, from distinct odd terms** (Dingus176's repair). -/
theorem lam_le_ladder {m S : ℕ} (hcyc : shortcutStep^[S] m = m)
    (hprim : ∀ p, 0 < p → p < S → shortcutStep^[p] m ≠ m) (hm : 0 < m)
    (hmin : ∀ t < S, m ≤ shortcutStep^[t] m) (hS : 0 < S) {K' : ℕ}
    (hK' : oddBefore m S = K' + 1) :
    (S : ℝ) * Real.log 2 - (oddBefore m S : ℝ) * Real.log 3 ≤
      (1 / 3) * (1 / (m : ℝ) + (1 / 2) * (Real.log ((m : ℝ) + 2 * (K' : ℝ)) - Real.log m)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmR : (0 : ℝ) < m := by linarith
  have h1 := CycleOddProduct.lam_le_sum hcyc hm
  have h2 : ∑ i ∈ Finset.range S, (if shortcutStep^[i] m % 2 = 1 then
        1 / (3 * (shortcutStep^[i] m : ℝ)) else 0) ≤
      ∑ i ∈ Finset.range (oddBefore m S), 1 / (3 * ((m + 2 * i : ℕ) : ℝ)) :=
    CycleOddDistinct.sum_odd_le hcyc hprim hm hS hmin (fun x => 1 / (3 * (x : ℝ)))
      (fun a b ha hab => by
        show 1 / (3 * (b : ℝ)) ≤ 1 / (3 * (a : ℝ))
        have ha' : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
        have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
        exact one_div_le_one_div_of_le (by positivity) (by linarith))
  have h3 : ∑ i ∈ Finset.range (oddBefore m S), 1 / (3 * ((m + 2 * i : ℕ) : ℝ)) =
      (1 / 3) * ∑ i ∈ Finset.range (K' + 1), 1 / ((m : ℝ) + 2 * (i : ℝ)) := by
    rw [hK', Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    push_cast
    rw [one_div_mul_one_div]
  have h4 := OddReciprocalLog.sum_inv_le_log hmR K'
  have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  linarith

/-- **`μ < μ*(K)` on every cycle** (Rhin explicit, no `hlam`). -/
theorem mu_lt_muStar_of_prim (hrhin : PeriodicRank.RhinTwoLogBound) {m S : ℕ}
    (hcyc : shortcutStep^[S] m = m) (hprim : ∀ p, 0 < p → p < S → shortcutStep^[p] m ≠ m)
    (hm : 0 < m) (hmin : ∀ t < S, m ≤ shortcutStep^[t] m) (hS : 0 < S) :
    mu m S (oddBefore m S) < muStar (oddBefore m S) := by
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKpos : 0 < oddBefore m S := CycleComplexityAllLambda.oddBefore_pos hcyc hm hmin hS
  obtain ⟨K', hK'⟩ : ∃ K', oddBefore m S = K' + 1 := ⟨oddBefore m S - 1, by omega⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmR : (0 : ℝ) < m := by linarith
  have hKR : (0 : ℝ) < (oddBefore m S : ℝ) := by exact_mod_cast hKpos
  have hΛ := lam_le_ladder hcyc hprim hm hmin hS hK'
  have h1m : 1 / (m : ℝ) ≤ 1 := by
    rw [div_le_one hmR]
    exact hm1
  have hlog3 : Real.log 3 ≤ Real.log 2 + 1 / 2 := by
    rw [log_three_eq]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    linarith
  have hl2 := Real.log_two_gt_d9
  have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hlogK0 : 0 ≤ Real.log (oddBefore m S : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hKpos
  have hl484 : 0 ≤ Real.log (484 / 3) := Real.log_nonneg (by norm_num)
  have hstar : muStar (oddBefore m S) * Real.log 2 =
      (143 / 10) * Real.log (oddBefore m S) + Real.log (484 / 3) + Real.log 2 := by
    rw [muStar, Real.logb, Real.logb]; field_simp
  have hlb : Real.logb 2 m * Real.log 2 = Real.log m := by
    rw [Real.logb]; field_simp
  have hlnm : Real.log m < (143 / 10) * Real.log (oddBefore m S) + Real.log (484 / 3) := by
    have h := mul_lt_mul_of_pos_right (CycleComplexityAllLambda.logb_lt_muStar hrhin hcyc hm
      hmin hS) l2
    rw [hlb, sub_mul, one_mul, hstar] at h
    linarith
  have hmu : mu m S (oddBefore m S) * Real.log 2 =
      Real.log m + ((S : ℝ) * Real.log 2 - (oddBefore m S : ℝ) * Real.log 3) := by
    rw [mu, div_mul_cancel₀ _ l2.ne']
    ring
  refine lt_of_mul_lt_mul_right ?_ l2.le
  rw [hmu, hstar]
  rcases le_or_gt (oddBefore m S) m with hKm | hKm
  · -- `K ≤ m`: `Λ < log 2`
    have hK1 : (K' : ℝ) + 1 ≤ m := by exact_mod_cast (show K' + 1 ≤ m by omega)
    have hle : (m : ℝ) + 2 * (K' : ℝ) ≤ 3 * m := by linarith
    have hlog : Real.log ((m : ℝ) + 2 * (K' : ℝ)) ≤ Real.log 3 + Real.log m := by
      rw [← Real.log_mul (by norm_num) hmR.ne']
      exact Real.log_le_log (by positivity) hle
    linarith
  · -- `m < K`: `log m < log K` and `Λ ≤ 1/3 + (log 3 + log K)/6`
    have hKeq : (oddBefore m S : ℝ) = (K' : ℝ) + 1 := by
      rw [hK']
      push_cast
      ring
    have hmK' : (m : ℝ) ≤ K' := by exact_mod_cast (show m ≤ K' by omega)
    have hle : (m : ℝ) + 2 * (K' : ℝ) ≤ 3 * (oddBefore m S : ℝ) := by linarith
    have hlog : Real.log ((m : ℝ) + 2 * (K' : ℝ)) ≤ Real.log 3 + Real.log (oddBefore m S : ℝ) := by
      rw [← Real.log_mul (by norm_num) hKR.ne']
      exact Real.log_le_log (by positivity) hle
    have hlt : Real.log m < Real.log (oddBefore m S : ℝ) :=
      Real.log_lt_log hmR (by exact_mod_cast hKm)
    linarith

/-- **Corollary 3 of `CycleComplexityRhin` without `hlam`.** Under `PeriodicRank.RhinTwoLogBound`
(explicit hypothesis, not an axiom), at the minimum `m` of a positive integral cycle of least
period `S`, every length `L ≥ (γ μ*(K) + β + 1)/(γ - α)` with `α L + β < S` has
`α L + β < p_v(L)`, for every `K`, with no condition on `2^S` against `3^K`. -/
theorem blockComplexity_gt_of_rhin_of_prim (hrhin : PeriodicRank.RhinTwoLogBound) {m S : ℕ}
    (hcyc : shortcutStep^[S] m = m) (hprim : ∀ p, 0 < p → p < S → shortcutStep^[p] m ≠ m)
    (hm : 0 < m) (hmin : ∀ t < S, m ≤ shortcutStep^[t] m) (hS : 0 < S)
    {α β : ℝ} (hα : α < gamma) (L : ℕ)
    (hL : (gamma * muStar (oddBefore m S) + β + 1) / (gamma - α) ≤ L)
    (hroom : α * L + β < S) :
    α * L + β < (blockComplexity (parityWord m S) L : ℝ) := by
  have hT := blockComplexity_ge hcyc hprim hm L
  have hmu := mu_lt_muStar_of_prim hrhin hcyc hprim hm hmin hS
  have hgpos : 0 < gamma := by
    unfold gamma
    exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  have hga : 0 < gamma - α := by linarith
  rw [div_le_iff₀ hga] at hL
  have h1 : α * L + β < gamma * (L - mu m S (oddBefore m S)) - 1 := by
    have := mul_lt_mul_of_pos_left hmu hgpos
    nlinarith
  exact lt_of_lt_of_le (lt_min hroom h1) hT

end CollatzConjecture.CycleComplexityNoLam
