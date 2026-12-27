import Collatz.Community.Ledger.ReturnIncidenceRhinCutoff
import Collatz.Community.Ledger.DeRhinStretch

/-!
# Reducible cycles have S ≤ 3873 under Matveev

Route n-fbf1aa9fdc: `reducible_cycle_length_lt` gives S < 10^12 under
`MatveevTwoThree`; `RepeatedStretchSites.DeRhin.twoLog_below_qBr'` (no outside
hypothesis, K < qBr') bounds δ = 1 - 3^K/2^S below by 1/(485 S^14); line (8)
`eight_of_reducible` then gives S/10 < 31 log₂ S + 2 log₂ 485, i.e.
2^(S/10) < 485² S^31, which fails for every S ≥ 3874 (base case by kernel
decide on the tenth power, then induction via ln(1+1/S) ≤ 1/S).
-/

set_option maxRecDepth 16384
set_option exponentiation.threshold 500

namespace CollatzConjecture
namespace ReducibleS3873

open ReturnIncidence ReturnIncidenceSize ReturnIncidenceHeights
  ReturnIncidenceEightRChain ReturnIncidenceEightReducible
  ReturnIncidenceReducibleCutoff ReturnIncidenceRhinCutoff

/-- 485² S^31 ≤ 2^(S/10) for S ≥ 3874. -/
theorem pow_bound (S : ℕ) (hS : 3874 ≤ S) :
    (485 : ℝ) ^ 2 * S ^ 31 ≤ 2 ^ ((S : ℝ) / 10) := by
  induction S, hS using Nat.le_induction with
  | base =>
      have hnat : (485 ^ 2 * 3874 ^ 31) ^ 10 ≤ 2 ^ 3874 := by decide +kernel
      have h1 : ((485 : ℝ) ^ 2 * ((3874 : ℕ) : ℝ) ^ 31) ^ 10 ≤ (2 : ℝ) ^ 3874 := by
        exact_mod_cast hnat
      have hA : (0 : ℝ) ≤ (485 : ℝ) ^ 2 * ((3874 : ℕ) : ℝ) ^ 31 := by positivity
      have h2 : ((485 : ℝ) ^ 2 * ((3874 : ℕ) : ℝ) ^ 31)
          = (((485 : ℝ) ^ 2 * ((3874 : ℕ) : ℝ) ^ 31) ^ 10) ^ ((1 : ℝ) / 10) := by
        rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul hA]
        norm_num
      have h3 : ((2 : ℝ) ^ 3874) ^ ((1 : ℝ) / 10) = (2 : ℝ) ^ (((3874 : ℕ) : ℝ) / 10) := by
        rw [← Real.rpow_natCast _ 3874, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h2, ← h3]
      exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  | succ n hn ih =>
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hstep : ((n : ℝ) + 1) ^ 31 ≤ 2 ^ ((1 : ℝ) / 10) * n ^ 31 := by
        have hlog : Real.log (((n : ℝ) + 1) ^ 31)
            ≤ Real.log (2 ^ ((1 : ℝ) / 10) * n ^ 31) := by
          rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
            Real.log_rpow (by norm_num), Real.log_pow]
          have h1 : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
            have h2 : Real.log (((n : ℝ) + 1) / n) ≤ ((n : ℝ) + 1) / n - 1 :=
              Real.log_le_sub_one_of_pos (by positivity)
            rw [Real.log_div (by positivity) (ne_of_gt hn0)] at h2
            have h3 : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
            linarith
          have hln2 : (0.693 : ℝ) < Real.log 2 := by
            have := Real.log_two_gt_d9; linarith
          have hn3874 : (3874 : ℝ) ≤ n := by exact_mod_cast hn
          have h4 : (31 : ℝ) / n ≤ 31 / 3874 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn3874
          push_cast
          have h5 : 31 * (Real.log ((n : ℝ) + 1) - Real.log n) ≤ 31 / n := by
            have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 31)
            convert this using 1 <;> ring
          linarith [h5, h4, hln2]
        exact Real.log_le_log_iff (by positivity) (by positivity) |>.mp hlog
      have h2 : (2 : ℝ) ^ (((n : ℝ) + 1) / 10)
          = 2 ^ ((1 : ℝ) / 10) * 2 ^ ((n : ℝ) / 10) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1; ring
      push_cast
      calc (485 : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 31
          ≤ (485 : ℝ) ^ 2 * (2 ^ ((1 : ℝ) / 10) * (n : ℝ) ^ 31) := by
            apply mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = 2 ^ ((1 : ℝ) / 10) * ((485 : ℝ) ^ 2 * (n : ℝ) ^ 31) := by ring
        _ ≤ 2 ^ ((1 : ℝ) / 10) * (2 : ℝ) ^ ((n : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (2 : ℝ) ^ (((n : ℝ) + 1) / 10) := h2.symm

theorem reducible_S_le_3873 (hLF : MatveevTwoThree) {x S : ℕ} (hS : 0 < S)
    (hcyc : shortcutStep^[S] x = x)
    (hprim : ∀ s, 0 < s → s < S → shortcutStep^[s] x ≠ x)
    (hmin : ∀ t, x ≤ shortcutStep^[t] x) (h7 : 7 ≤ x)
    {t1 : ℕ} (ht1 : t1 < S) (hmax : ∀ t, shortcutStep^[t] x ≤ shortcutStep^[t1] x)
    (hred : ∃ gs fin uf, RChain (word x S) single gs fin uf ∧ ∃ ℓ, fin.count ℓ = 1) :
    S ≤ 3873 := by
  by_contra hge
  push_neg at hge
  set K := (word x S).count true with hKdef
  have hS12 : S < 10 ^ 12 :=
    reducible_cycle_length_lt hLF hS hcyc hprim hmin h7 ht1 hmax hred
  have hKS : K ≤ S := count_word_le x S
  have h3K : 3 ^ K < 2 ^ S :=
    (cycle_pow_bounds hS (by omega) hcyc hmin).1
  have hK1 : 1 ≤ K := by
    by_contra h0
    push_neg at h0
    interval_cases K
    have h2 := (cycle_pow_bounds hS (by omega) hcyc hmin).2
    rw [← hKdef] at h2
    simp at h2
    have : 2 ≤ 2 ^ S := Nat.one_lt_two_pow_iff.mpr (by omega)
    omega
  have hKq : K < Logs23.qBr' := by
    have h1 : (10 : ℕ) ^ 12 < Logs23.qBr' := by decide +kernel
    omega
  have htwo : 2 ^ S < 485 * S ^ 14 * (2 ^ S - 3 ^ K) :=
    RepeatedStretchSites.DeRhin.twoLog_below_qBr' S K hK1 hKS h3K hKq
  have h8 := eight_of_reducible hS hcyc hprim hmin h7 ht1 hmax hred
  -- δ bound in reals: 1 / (1 - 3^K/2^S) < 485 * S^14
  have hSpos : (0 : ℝ) < S := by exact_mod_cast hS
  have h2S : (0 : ℝ) < 2 ^ S := by positivity
  have hδ : 1 / (1 - (3 : ℝ) ^ K / 2 ^ S) < 485 * S ^ 14 := by
    have hgap : (0 : ℝ) < 2 ^ S - 3 ^ K := by
      have : (3 : ℝ) ^ K < 2 ^ S := by exact_mod_cast h3K
      linarith
    have heq : 1 / (1 - (3 : ℝ) ^ K / 2 ^ S) = 2 ^ S / (2 ^ S - 3 ^ K) := by
      field_simp
    rw [heq, div_lt_iff₀ hgap]
    have hcast : (2 : ℝ) ^ S < 485 * S ^ 14 * (2 ^ S - 3 ^ K) := by
      have h' : ((2 ^ S : ℕ) : ℝ) < ((485 * S ^ 14 * (2 ^ S - 3 ^ K) : ℕ) : ℝ) := by
        exact_mod_cast htwo
      push_cast [Nat.cast_sub h3K.le] at h'
      convert h' using 1 <;> ring
    linarith [hcast]
  have hlogδ : Real.logb 2 (1 / (1 - (3 : ℝ) ^ K / 2 ^ S))
      < Real.logb 2 (485 * S ^ 14) := by
    apply Real.logb_lt_logb (by norm_num)
    · apply div_pos one_pos
      have hlt : (3 : ℝ) ^ K / 2 ^ S < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast h3K
      linarith
    · exact hδ
  have hlog485 : Real.logb 2 (485 * (S : ℝ) ^ 14)
      = Real.logb 2 485 + 14 * Real.logb 2 S := by
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow]
    push_cast
    ring
  -- S/10 < 31 log₂ S + 2 log₂ 485
  have hmain : (S : ℝ) / 10 < 31 * Real.logb 2 S + 2 * Real.logb 2 485 := by
    have := h8
    rw [← hKdef] at this
    rw [hlog485] at hlogδ
    linarith
  -- exponentiate: 2^(S/10) < 485² S^31
  have hexp : (2 : ℝ) ^ ((S : ℝ) / 10) < 485 ^ 2 * S ^ 31 := by
    have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
    have hlogS : Real.logb 2 S = Real.log S / Real.log 2 := rfl
    have hlog485' : Real.logb 2 (485 : ℝ) = Real.log 485 / Real.log 2 := rfl
    have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : Real.log (2 ^ ((S : ℝ) / 10)) < Real.log (485 ^ 2 * (S : ℝ) ^ 31) := by
      rw [Real.log_rpow (by norm_num),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
      rw [hlogS, hlog485'] at hmain
      have h := hmain
      field_simp at h
      nlinarith [h, hln2]
    exact Real.log_lt_log_iff (by positivity) (by positivity) |>.mp hlt
  have hbound := pow_bound S hge
  linarith

end ReducibleS3873
end CollatzConjecture
