import Mathlib
import Collatz.Community.Ledger.DivergentOddDensity

/-! # Odd-step density `≥ log 2/log 3 - ε` for an unbounded orbit

`certificate`: every `a/b < log 2/log 3` satisfies `(3m+1)^a ≤ 2^b m^a` for some `m > 0`
(`(3 + 1/m)^a → 3^a < 2^b`). With `DivergentOddDensity.odd_density` this gives `odd_density`:
for every `ε > 0`, past any time an unbounded shortcut orbit has a point from which every window
of `k` steps contains at least `(log 2/log 3 - ε) k` odd steps. -/

namespace CollatzConjecture.DivergentOddDensityReal

open CollatzConjecture Finset Filter Topology

/-- Every rational `a/b < log 2/log 3` is certified at some level `m > 0`. -/
theorem certificate {a b : ℕ} (h : (a : ℝ) * Real.log 3 < b * Real.log 2) :
    ∃ m, 0 < m ∧ (3 * m + 1) ^ a ≤ 2 ^ b * m ^ a := by
  have h3 : (3 : ℝ) ^ a < 2 ^ b := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    exact h
  have ht : Tendsto (fun m : ℕ => ((3 : ℝ) + 1 / m) ^ a) atTop (𝓝 ((3 + 0) ^ a)) :=
    ((tendsto_const_nhds (x := (3 : ℝ))).add tendsto_one_div_atTop_nhds_zero_nat).pow a
  rw [add_zero] at ht
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds h3))
  refine ⟨M + 1, by omega, ?_⟩
  have hlt := hM (M + 1) (by omega)
  have hm : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
  have key : ((3 * (M + 1) + 1 : ℕ) : ℝ) ^ a ≤ 2 ^ b * ((M + 1 : ℕ) : ℝ) ^ a := by
    have e : ((3 * (M + 1) + 1 : ℕ) : ℝ) = (3 + 1 / ((M + 1 : ℕ) : ℝ)) * ((M + 1 : ℕ) : ℝ) := by
      field_simp
      push_cast
      ring
    rw [e, mul_pow]
    exact mul_le_mul_of_nonneg_right hlt.le (by positivity)
  exact_mod_cast key

/-- Past any time, an unbounded orbit has a point from which every window of `k` shortcut
steps contains at least `(log 2/log 3 - ε) k` odd steps. -/
theorem odd_density {n : ℕ} (hn : 0 < n) (hdiv : ∀ B, ∃ i, B < shortcutStep^[i] n) {ε : ℝ}
    (hε : 0 < ε) (N : ℕ) :
    ∃ i, N ≤ i ∧ ∀ k, (Real.log 2 / Real.log 3 - ε) * k ≤
      ((∑ j ∈ range k, shortcutStep^[j] (shortcutStep^[i] n) % 2 : ℕ) : ℝ) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hθ : 0 < Real.log 2 / Real.log 3 := div_pos (Real.log_pos one_lt_two) hl3
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt (sub_lt_self _ hε) hθ)
  have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (le_max_right _ _) hq1
  have hnum : 0 < q.num := Rat.num_pos.mpr (by exact_mod_cast hq0)
  have hb : (0 : ℝ) < (q.den : ℕ) := by exact_mod_cast q.den_pos
  have hqab : (q : ℝ) = ((q.num.toNat : ℕ) : ℝ) / ((q.den : ℕ) : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    have h1 : ((q.num.toNat : ℤ) : ℝ) = (q.num : ℝ) := by rw [Int.toNat_of_nonneg hnum.le]
    rw [← h1]
    norm_cast
  have hlt : ((q.num.toNat : ℕ) : ℝ) * Real.log 3 < ((q.den : ℕ) : ℝ) * Real.log 2 := by
    have h2 := hq2
    rw [hqab, div_lt_div_iff₀ hb hl3] at h2
    linarith
  obtain ⟨m, hm, hab⟩ := certificate hlt
  obtain ⟨i, hi, h⟩ := DivergentOddDensity.odd_density hn hdiv hm hab N
  refine ⟨i, hi, fun k => ?_⟩
  have hk := h k
  generalize (∑ j ∈ range k, shortcutStep^[j] (shortcutStep^[i] n) % 2) = e at hk ⊢
  have hk' : ((q.num.toNat : ℕ) : ℝ) * k ≤ ((q.den : ℕ) : ℝ) * e := by exact_mod_cast hk
  calc (Real.log 2 / Real.log 3 - ε) * k ≤ q * k :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hq1.le) (by positivity)
    _ = ((q.num.toNat : ℕ) : ℝ) * k / ((q.den : ℕ) : ℝ) := by rw [hqab]; ring
    _ ≤ e := by rw [div_le_iff₀ hb]; linarith

end CollatzConjecture.DivergentOddDensityReal
