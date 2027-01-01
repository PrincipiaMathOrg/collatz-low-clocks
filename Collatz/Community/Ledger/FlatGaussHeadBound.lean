import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring

/-!
Stage 9 for jackrichardson's flat Gauss spectrum / parity grouping
note n-d9a7c371d9 (part lean-f926bf62ffe3), using the `E_s` series
and head-bound discussion in n-3e40b701ef.

Credit: the mechanism and paper proof are jackrichardson's.  This
file formalizes only the arithmetic consumer step for

`E = 1 + 2 * sum_{even h >= 2} (3/4)^h C_h`,

written with `h = 2k+2`, so `(3/4)^h = (9/16)^(k+1)`.

Correction: the head coefficient for `h = 2,4,6,8,10` is
`2 * sum (3/4)^h = 2.4266...`, not `1.212...`, and the tail bound
is `2 * sum_{even h >= 12} (3/4)^h = 0.1448...`, not `0.0655...`.
Thus `|C_h| <= 0.15` on the head plus `|C_h| <= 1` on the tail does
not by itself imply `E <= 9/7`; an abstract counterexample is proved
below.  The corrected sufficient head bound `|C_h| <= 1/20` does
imply `E <= 9/7`.

Explicit gaps, not claimed: identifying this abstract `E` with the
actual `E_s = 7 B_{s+1} / B_s`, proving the head bound for the actual
correlations `C_h^(s)`, `C_h` decay, and server landing of stages
1-9.  Neither callback is discharged; Collatz is not proved.
-/

namespace FlatGaussHeadBound

/-- The abstract `E_s` series from n-d9a7c371d9 / n-3e40b701ef,
indexed by `h = 2k+2`. -/
noncomputable def Eof (C : ℕ → ℝ) : ℝ :=
  1 + 2 * ∑' k : ℕ, (9 / 16 : ℝ) ^ (k + 1) * C (2 * k + 2)

theorem summable_pow_succ :
    Summable fun k : ℕ => (9 / 16 : ℝ) ^ (k + 1) := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 9 / 16)
    (by norm_num : (9 / 16 : ℝ) < 1)).mul_left (9 / 16 : ℝ)
  simpa [pow_succ'] using h

theorem summable_terms {C : ℕ → ℝ}
    (hC : ∀ k : ℕ, |C (2 * k + 2)| ≤ 1) :
    Summable fun k : ℕ => (9 / 16 : ℝ) ^ (k + 1) * C (2 * k + 2) := by
  apply Summable.of_norm_bounded summable_pow_succ
  intro k
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hp : |(9 / 16 : ℝ)| = 9 / 16 := by norm_num
  rw [hp]
  have hpow : (0:ℝ) ≤ (9 / 16) ^ (k + 1) := by positivity
  calc (9 / 16 : ℝ) ^ (k + 1) * |C (2 * k + 2)|
      ≤ (9 / 16 : ℝ) ^ (k + 1) * 1 :=
        mul_le_mul_of_nonneg_left (hC k) hpow
    _ = (9 / 16 : ℝ) ^ (k + 1) := mul_one _

theorem tsum_pow_add_six :
    ∑' k : ℕ, (9 / 16 : ℝ) ^ (k + 6)
      = (9 / 16 : ℝ) ^ 6 / (1 - 9 / 16) := by
  have h : (fun k : ℕ => (9 / 16 : ℝ) ^ (k + 6))
      = fun k : ℕ => (9 / 16 : ℝ) ^ 6 * (9 / 16 : ℝ) ^ k := by
    funext k
    rw [← pow_add]
    congr 1
    ring
  rw [h, tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num) (by norm_num), ← div_eq_mul_inv]

/-- Corrected sufficient head bound: if every even correlation is at
most `1` in absolute value and the head correlations
`C_2, C_4, C_6, C_8, C_10` are at most `1/20`, then the abstract
`E` series is at most `9/7`. -/
theorem Eof_le_of_head {C : ℕ → ℝ}
    (hC : ∀ k : ℕ, |C (2 * k + 2)| ≤ 1)
    (hhead : ∀ k : ℕ, k < 5 → |C (2 * k + 2)| ≤ 1 / 20) :
    Eof C ≤ 9 / 7 := by
  have hsumm := summable_terms hC
  have hsplit := (hsumm.sum_add_tsum_nat_add 5).symm
  have hhead_bound :
      ∑ k ∈ Finset.range 5, (9 / 16 : ℝ) ^ (k + 1) * C (2 * k + 2)
        ≤ (1 / 20) * ∑ k ∈ Finset.range 5, (9 / 16 : ℝ) ^ (k + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hk5 : k < 5 := Finset.mem_range.mp hk
    have hpow : (0:ℝ) ≤ (9 / 16) ^ (k + 1) := by positivity
    calc (9 / 16 : ℝ) ^ (k + 1) * C (2 * k + 2)
        ≤ (9 / 16 : ℝ) ^ (k + 1) * |C (2 * k + 2)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hpow
      _ ≤ (9 / 16 : ℝ) ^ (k + 1) * (1 / 20) :=
          mul_le_mul_of_nonneg_left (hhead k hk5) hpow
      _ = (1 / 20) * (9 / 16 : ℝ) ^ (k + 1) := by ring
  have htail_summ :
      Summable fun k : ℕ => (9 / 16 : ℝ) ^ (k + 6) := by
    have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 9 / 16)
      (by norm_num : (9 / 16 : ℝ) < 1)).mul_left ((9 / 16 : ℝ) ^ 6)
    have heq : (fun k : ℕ => (9 / 16 : ℝ) ^ 6 * (9 / 16 : ℝ) ^ k)
        = fun k : ℕ => (9 / 16 : ℝ) ^ (k + 6) := by
      funext k
      rw [← pow_add]
      congr 1
      ring
    rwa [heq] at h
  have htail_bound :
      ∑' k : ℕ, (9 / 16 : ℝ) ^ (k + 5 + 1) * C (2 * (k + 5) + 2)
        ≤ ∑' k : ℕ, (9 / 16 : ℝ) ^ (k + 6) := by
    apply Summable.tsum_le_tsum _ ((summable_nat_add_iff 5).mpr hsumm) htail_summ
    intro k
    have hpow : (0:ℝ) ≤ (9 / 16) ^ (k + 5 + 1) := by positivity
    have hpow_eq : (9 / 16 : ℝ) ^ (k + 6) = (9 / 16 : ℝ) ^ (k + 5 + 1) := by
      congr 1
    rw [hpow_eq]
    calc (9 / 16 : ℝ) ^ (k + 5 + 1) * C (2 * (k + 5) + 2)
        ≤ (9 / 16 : ℝ) ^ (k + 5 + 1) * |C (2 * (k + 5) + 2)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hpow
      _ ≤ (9 / 16 : ℝ) ^ (k + 5 + 1) * 1 :=
          mul_le_mul_of_nonneg_left (hC (k + 5)) hpow
      _ = (9 / 16 : ℝ) ^ (k + 5 + 1) := mul_one _
  unfold Eof
  rw [hsplit]
  have hnum :
      (1:ℝ) + 2 * ((1 / 20) * ∑ k ∈ Finset.range 5, (9 / 16 : ℝ) ^ (k + 1)
        + (9 / 16 : ℝ) ^ 6 / (1 - 9 / 16)) ≤ 9 / 7 := by
    norm_num [Finset.sum_range_succ]
  calc 1 + 2 * (∑ k ∈ Finset.range 5, (9 / 16 : ℝ) ^ (k + 1) * C (2 * k + 2)
        + ∑' k : ℕ, (9 / 16 : ℝ) ^ (k + 5 + 1) * C (2 * (k + 5) + 2))
      ≤ 1 + 2 * ((1 / 20) * ∑ k ∈ Finset.range 5, (9 / 16 : ℝ) ^ (k + 1)
          + ∑' k : ℕ, (9 / 16 : ℝ) ^ (k + 6)) := by
        have := add_le_add hhead_bound htail_bound
        linarith
    _ = 1 + 2 * ((1 / 20) * ∑ k ∈ Finset.range 5, (9 / 16 : ℝ) ^ (k + 1)
          + (9 / 16 : ℝ) ^ 6 / (1 - 9 / 16)) := by
        rw [tsum_pow_add_six]
    _ ≤ 9 / 7 := hnum

/-- The abstract correlation sequence saturating the published
`0.15` head bound and the `1` tail bound. -/
noncomputable def Cbad (h : ℕ) : ℝ := if h ≤ 10 then 3 / 20 else 1

theorem Cbad_even_head (k : ℕ) (hk : k < 5) :
    Cbad (2 * k + 2) = 3 / 20 := by
  unfold Cbad
  rw [if_pos]
  omega

theorem Cbad_even_tail (k : ℕ) :
    Cbad (2 * (k + 5) + 2) = 1 := by
  unfold Cbad
  rw [if_neg]
  omega

/-- The published `0.15` head bound does not by itself imply
`E <= 9/7`: the abstract saturating sequence gives `E > 9/7`.
This does not disprove the bound for the actual correlations, which
may satisfy extra constraints. -/
theorem Eof_Cbad_gt : 9 / 7 < Eof Cbad := by
  have hC : ∀ k : ℕ, |Cbad (2 * k + 2)| ≤ 1 := by
    intro k
    by_cases hk : k < 5
    · rw [Cbad_even_head k hk]
      norm_num
    · have : Cbad (2 * k + 2) = 1 := by
        unfold Cbad
        rw [if_neg]
        omega
      rw [this]
      norm_num
  have hsumm := summable_terms hC
  have hsplit := (hsumm.sum_add_tsum_nat_add 5).symm
  have hhead_eq :
      ∑ k ∈ Finset.range 5, (9 / 16 : ℝ) ^ (k + 1) * Cbad (2 * k + 2)
        = (3 / 20) * ∑ k ∈ Finset.range 5, (9 / 16 : ℝ) ^ (k + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Cbad_even_head k (Finset.mem_range.mp hk)]
    ring
  have htail_eq :
      ∑' k : ℕ, (9 / 16 : ℝ) ^ (k + 5 + 1) * Cbad (2 * (k + 5) + 2)
        = ∑' k : ℕ, (9 / 16 : ℝ) ^ (k + 6) := by
    apply tsum_congr
    intro k
    rw [Cbad_even_tail k, mul_one]
  unfold Eof
  rw [hsplit, hhead_eq, htail_eq, tsum_pow_add_six]
  norm_num [Finset.sum_range_succ]

#print axioms Eof_le_of_head
#print axioms Eof_Cbad_gt

end FlatGaussHeadBound
