import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Binomial tail Chernoff bound at `p* = ln 2 / ln 3`

Words of length `L` with odd density at least `p*` are exactly the
non-contracting words (`3^o ≥ 2^L ↔ o/L ≥ ln2/ln3`).  Their count is at
most `(2 * exp (-D))^L` with `D = D(p* ‖ 1/2) ≈ 0.0346882`, i.e. about
`1.93181^L`, a saving of `exp (-D) ≈ 0.96591` per step against `2^L`.
Proof is the elementary theta method with `t = p/(1-p) > 1`.
-/

namespace CollatzConjecture.BinomialTailChernoff

open Finset Real

noncomputable def pstar : ℝ := Real.log 2 / Real.log 3

noncomputable def Dstar : ℝ :=
  pstar * Real.log (2 * pstar) + (1 - pstar) * Real.log (2 * (1 - pstar))

theorem pstar_pos : 0 < pstar := by
  unfold pstar
  positivity

theorem pstar_lt_one : pstar < 1 := by
  unfold pstar
  rw [div_lt_one (Real.log_pos (by norm_num))]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem half_lt_pstar : (1 : ℝ) / 2 < pstar := by
  unfold pstar
  rw [lt_div_iff₀ (Real.log_pos (by norm_num))]
  have h : Real.log 3 < Real.log 4 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith

/-- Chernoff bound: the number of words of length `L` with at least `a`
odd steps, for `a ≥ p* * L`, is at most `(2 * exp (-D*))^L`. -/
theorem tail_le (L a : ℕ) (ha : pstar * L ≤ a) :
    (∑ o ∈ Finset.Icc a L, (Nat.choose L o : ℝ)) ≤
      (2 * Real.exp (-Dstar)) ^ L := by
  set p := pstar with hp
  have hp0 : 0 < p := pstar_pos
  have hp1 : p < 1 := pstar_lt_one
  have hp2 : (1 : ℝ) / 2 < p := half_lt_pstar
  set t : ℝ := p / (1 - p) with ht
  have ht1 : 1 < t := by
    rw [ht, lt_div_iff₀ (by linarith)]
    linarith
  have ht0 : 0 < t := by linarith
  -- Tail bound by t^{-a} (1+t)^L.
  have hterm : ∀ o ∈ Finset.Icc a L,
      (Nat.choose L o : ℝ) ≤ (Nat.choose L o : ℝ) * t ^ o / t ^ a := by
    intro o ho
    rw [Finset.mem_Icc] at ho
    have hpow : t ^ a ≤ t ^ o :=
      pow_le_pow_right₀ (le_of_lt ht1) ho.1
    rw [le_div_iff₀ (pow_pos ht0 a)]
    have hc : (0 : ℝ) ≤ Nat.choose L o := by positivity
    calc (Nat.choose L o : ℝ) * t ^ a
        ≤ (Nat.choose L o : ℝ) * t ^ o :=
          mul_le_mul_of_nonneg_left hpow hc
      _ = (Nat.choose L o : ℝ) * t ^ o := rfl
  have hsum1 : (∑ o ∈ Finset.Icc a L, (Nat.choose L o : ℝ)) ≤
      (∑ o ∈ Finset.Icc a L, (Nat.choose L o : ℝ) * t ^ o) / t ^ a := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum hterm
  have hsum2 : (∑ o ∈ Finset.Icc a L, (Nat.choose L o : ℝ) * t ^ o) ≤
      (1 + t) ^ L := by
    have hfull : (∑ o ∈ Finset.range (L + 1),
        (Nat.choose L o : ℝ) * t ^ o) = (1 + t) ^ L := by
      rw [add_comm (1 : ℝ) t, add_pow]
      apply Finset.sum_congr rfl
      intro o _
      rw [one_pow, mul_one]
      ring
    rw [← hfull]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro o ho
      rw [Finset.mem_Icc] at ho
      exact Finset.mem_range.mpr (by omega)
    · intro o _ _
      positivity
  have htail : (∑ o ∈ Finset.Icc a L, (Nat.choose L o : ℝ)) ≤
      (1 + t) ^ L / t ^ a :=
    le_trans hsum1 (div_le_div_of_nonneg_right hsum2 (le_of_lt (pow_pos ht0 a)))
  -- Rewrite the right side as exp (L * (log 2 - D*)).
  have hlogt : Real.log t = Real.log p - Real.log (1 - p) := by
    rw [ht, Real.log_div (ne_of_gt hp0) (by linarith)]
  have h1t : (1 : ℝ) + t = 1 / (1 - p) := by
    rw [ht]
    field_simp
    ring
  have hlog1t : Real.log (1 + t) = -Real.log (1 - p) := by
    rw [h1t, Real.log_div one_ne_zero (by linarith), Real.log_one,
      zero_sub]
  have hD : Real.log 2 - Dstar =
      -p * Real.log p - (1 - p) * Real.log (1 - p) := by
    unfold Dstar
    rw [← hp, Real.log_mul (by norm_num) (ne_of_gt hp0),
      Real.log_mul (by norm_num) (by linarith : (1 - p) ≠ 0)]
    ring
  have hexp : (1 + t) ^ L / t ^ a ≤ (2 * Real.exp (-Dstar)) ^ L := by
    have hpos : (0 : ℝ) < (1 + t) ^ L / t ^ a := by positivity
    rw [← Real.exp_log hpos]
    have hlog : Real.log ((1 + t) ^ L / t ^ a) =
        L * Real.log (1 + t) - a * Real.log t := by
      rw [Real.log_div (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
    rw [hlog, hlog1t, hlogt]
    have hlogtpos : 0 < Real.log t := Real.log_pos ht1
    have hkey : (L : ℝ) * (-Real.log (1 - p)) -
        a * (Real.log p - Real.log (1 - p)) ≤
        L * (Real.log 2 - Dstar) := by
      rw [hD]
      have h1 : (p * L : ℝ) * Real.log t ≤ a * Real.log t :=
        mul_le_mul_of_nonneg_right ha (le_of_lt hlogtpos)
      rw [hlogt] at h1
      nlinarith [h1]
    calc Real.exp ((L : ℝ) * (-Real.log (1 - p)) -
            a * (Real.log p - Real.log (1 - p)))
        ≤ Real.exp (L * (Real.log 2 - Dstar)) :=
          Real.exp_le_exp.mpr hkey
      _ = (2 * Real.exp (-Dstar)) ^ L := by
          rw [Real.exp_nat_mul]
          congr 1
          rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 2), Real.exp_neg,
            div_eq_mul_inv]
  exact le_trans htail hexp

#print axioms tail_le

end CollatzConjecture.BinomialTailChernoff
