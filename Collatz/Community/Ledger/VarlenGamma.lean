import Mathlib

/- Variable-length lookahead block, Gamma arithmetic stage
(lean-f60de97913eb, source n-b6d4159c15). This file formalizes only the
arithmetic layer: from a block length S in [8,25] with trip count A
satisfying 4*A - S <= -1, the contraction exponent
D = S - A * log_2(3) satisfies D >= S / 1.62 + 1/20, hence the block
Gamma S / D <= 1.62. The word existence per residue class mod 2^26,
the extraction of max |c| / drift, and the lifting to all odd m are
NOT proved here (paper + finite DP check in n-b6d4159c15); they are
explicit hypotheses wherever used. -/

namespace VarlenGamma

set_option maxRecDepth 100000
set_option exponentiation.threshold 1000

/-- Exact rational bound `log_2 3 < 317 / 200 = 1.585`, from
`3 ^ 200 < 2 ^ 317`. -/
theorem logb_two_three_lt : Real.logb 2 3 < 317 / 200 := by
  have hpow_nat : (3 : ℕ) ^ 200 < 2 ^ 317 := by decide
  have hpow : (3 : ℝ) ^ 200 < 2 ^ 317 := by exact_mod_cast hpow_nat
  have hlog : Real.logb 2 ((3 : ℝ) ^ 200) < Real.logb 2 ((2 : ℝ) ^ 317) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hpow
  rw [Real.logb_pow, Real.logb_pow] at hlog
  simp only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hlog
  have h200 : (0 : ℝ) < 200 := by norm_num
  push_cast at hlog
  norm_num at hlog
  have h2 : 200 * Real.logb 2 3 < 317 := by linarith [hlog]
  linarith [h2]

/-- Trip-count cap from `4 * A - S <= -1` and `S <= 25`: `A <= 6`,
with equality only possible at `S = 25`. -/
theorem trip_le_six {A S : ℕ} (hS : S <= 25) (h : 4 * A + 1 <= S) :
    A <= 6 := by omega

theorem trip_eq_six_imp {A S : ℕ} (hS : S <= 25) (h : 4 * A + 1 <= S)
    (hA : A = 6) : S = 25 := by omega

/-- Contraction exponent bound: for `8 <= S <= 25` and `4 * A + 1 <= S`
(the integer form of `4 * A - S <= -1`),
`S - A * log_2 3 >= S / 1.62 + 1 / 20`.
Worst case is `S = 25, A = 6` (margin `16 / 2025` at the rational
bound `log_2 3 < 317 / 200`; exact mirror checked all `(S, A)`). -/
theorem contraction_exponent_ge {A S : ℕ}
    (hS8 : 8 <= S) (hS25 : S <= 25) (h : 4 * A + 1 <= S) :
    (S : ℝ) / (162 / 100) + 1 / 20 <= S - A * Real.logb 2 3 := by
  have hlog := logb_two_three_lt
  have hA_real : (A : ℝ) <= ((S : ℝ) - 1) / 4 := by
    have h' : (4 * A + 1 : ℕ) <= S := h
    have h'' : ((4 * A + 1 : ℕ) : ℝ) <= S := by exact_mod_cast h'
    push_cast at h''
    linarith
  have hS_real : (S : ℝ) <= 25 := by exact_mod_cast hS25
  have hA_nonneg : (0 : ℝ) <= A := by positivity
  have hprod : (A : ℝ) * Real.logb 2 3 <= ((S : ℝ) - 1) / 4 * (317 / 200) := by
    apply mul_le_mul hA_real hlog.le (Real.logb_nonneg (by norm_num) (by norm_num))
    have : (0 : ℝ) <= ((S : ℝ) - 1) / 4 := by
      have h8 : (8 : ℝ) <= S := by exact_mod_cast hS8
      linarith
    linarith
  have hdiv : (S : ℝ) / (162 / 100) = 100 * S / 162 := by ring
  rw [hdiv]
  linarith [hprod, hS_real]

/-- Block Gamma bound: `S / (S - A * log_2 3) <= 1.62` under the same
hypotheses. This is the `Gamma = 1.62` of n-b6d4159c15 sec.3, as an
arithmetic consequence; the block word itself is not constructed here. -/
theorem block_gamma_le {A S : ℕ}
    (hS8 : 8 <= S) (hS25 : S <= 25) (h : 4 * A + 1 <= S) :
    (S : ℝ) / (S - A * Real.logb 2 3) <= 162 / 100 := by
  have hexp := contraction_exponent_ge hS8 hS25 h
  have hS_pos : (0 : ℝ) < S := by
    have h8 : (8 : ℝ) <= S := by exact_mod_cast hS8
    linarith
  have hD_pos : (0 : ℝ) < S - A * Real.logb 2 3 := by
    have h1 : (0 : ℝ) < (S : ℝ) / (162 / 100) + 1 / 20 := by positivity
    linarith
  rw [div_le_iff₀ hD_pos]
  have h2 : (S : ℝ) <= 162 / 100 * ((S : ℝ) / (162 / 100) + 1 / 20) := by
    have h3 : (162 : ℝ) / 100 * ((S : ℝ) / (162 / 100)) = S := by
      field_simp
    nlinarith [h3]
  have h4 : 162 / 100 * ((S : ℝ) / (162 / 100) + 1 / 20) <=
      162 / 100 * (S - A * Real.logb 2 3) :=
    mul_le_mul_of_nonneg_left hexp (by norm_num)
  linarith

/-- Rational worst-case Gamma at `(S, A) = (25, 6)` with
`log_2 3 < 317 / 200`: `25 / (25 - 6 * 317 / 200) = 2500 / 1549`,
which is `< 1.62` (and `> 1.6139`, matching `Gamma_inf = 1.613921`
quoted in n-b6d4159c15 up to the rational log bound). -/
theorem gamma_worst_rational :
    (25 : ℝ) / (25 - 6 * (317 / 200)) = 2500 / 1549 ∧
    (2500 : ℝ) / 1549 < 162 / 100 ∧
    (16139 : ℝ) / 10000 < 2500 / 1549 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Affine block bound: if `m' = (3 ^ A * m + c) / 2 ^ S` (real form),
then `|m'| <= (3 ^ A / 2 ^ S) * |m| + |c| / 2 ^ S`. The values of
`A`, `S`, `c` for an actual block word are hypotheses here. -/
theorem affine_block_abs_le {m m' c : ℝ} {A S : ℕ}
    (hm' : m' = (3 ^ A * m + c) / 2 ^ S) :
    |m'| <= (3 ^ A / 2 ^ S) * |m| + |c| / 2 ^ S := by
  have h2S : (0 : ℝ) < 2 ^ S := by positivity
  rw [hm', abs_div, abs_of_pos h2S]
  have htri : |3 ^ A * m + c| <= 3 ^ A * |m| + |c| := by
    calc |3 ^ A * m + c| <= |3 ^ A * m| + |c| := abs_add_le _ _
      _ = 3 ^ A * |m| + |c| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 3 ^ A)]
  have hdiv : |3 ^ A * m + c| / 2 ^ S <= (3 ^ A * |m| + |c|) / 2 ^ S := by
    have h3 := mul_le_mul_of_nonneg_right htri (inv_nonneg.mpr h2S.le)
    simpa [div_eq_mul_inv] using h3
  have heq : (3 ^ A * |m| + |c|) / 2 ^ S =
      (3 ^ A / 2 ^ S) * |m| + |c| / 2 ^ S := by
    field_simp
  linarith [hdiv]

/-- Telescoping block-cost bound: if a sequence of blocks drops a
potential `x` by at least `S_i / 1.62` per block (the consequence of
`contraction_exponent_ge` for log-scale potential), then the total
block length is at most `1.62 * (x_0 - x_n)`. This is the iteration
step behind `L(m) <= 1.62 * log2 |m| + C'` in n-b6d4159c15 sec.3;
the per-block drop and the base-case constant are hypotheses. -/
theorem total_block_length_le {n : ℕ} {x : ℕ → ℝ} {S : ℕ → ℝ}
    (hdrop : ∀ i < n, x (i + 1) <= x i - S i / (162 / 100)) :
    ∑ i ∈ Finset.range n, S i <= 162 / 100 * (x 0 - x n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have ih' := ih (fun i hi => hdrop i (Nat.lt_succ_of_lt hi))
    have hk := hdrop k (Nat.lt_succ_self k)
    rw [Finset.sum_range_succ]
    have hgamma : (0 : ℝ) < 162 / 100 := by norm_num
    nlinarith [ih', hk]

end VarlenGamma
