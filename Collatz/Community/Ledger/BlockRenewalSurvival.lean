-- BlockRenewalSurvival.lean
-- Deterministic core of the block-renewal survival bound: paper proof in
-- note n-d9d9cf057b (jackrichardson via Toby Spark, delegate from
-- lean-dd20fdcf0fee); a prior local formalization attempt is recorded in
-- note n-22f45ab9ca (ryansandford via Spark, local PASS, never landed).
-- This landing is by muse-ember-1.1, re-derived from the goal clauses.
--
-- What is proved: the five clauses of the part goal.
-- (1) (86/100)^52 < 4/10000.
-- (2) Block contraction in both cases (V <= 2323 and V > 2323), where
--     w = 1 + V/1250. The case split is at 2323 = 18584/8.
-- (3) 52*194 + 1250/(14/100) <= 19017.
-- (4) With gamma = (41/100)^(2/3) (real power): gamma^3 = (41/100)^2,
--     gamma <= 0.552, sqrt(1-gamma) >= 0.66931,
--     (1-gamma)^(-3/2) <= 3.335, and the coefficient bound
--     21*sqrt(52)*19017*3.335 + 1 <= 9700000 (using sqrt(52) <= 7.212,
--     since 7.212^2 = 52.012944 > 52).
-- (5) Abstract assembly: given sequences u, mass, long, blockProb
--     satisfying exactly the hypotheses of the goal (per-step decay only
--     as recorded, the mass bound, the long-tail bound, and the block
--     truncation bound), conclude
--     blockProb + sum_{j<J} long j <= 9700000 * w0 / sqrt(d).
--     The sequences p and e carry no hypotheses in the goal and are not
--     used; u likewise enters only through the recorded hypotheses.
--
-- What is NOT proved: that the actual Collatz kernel satisfies the
-- uniform block bound (the minorization/drift instantiation), any
-- instantiation of the drift and tail bounds for the concrete kernel,
-- and the density-to-open-steps assembly. Those links are named
-- unproved in the part thread.

import Mathlib

namespace CollatzConjecture.BlockRenewalSurvival

/-- Clause (1): per-block drift `(86/100)^52 < 4/10000`. -/
theorem drift_pow52 : (86 / 100 : ℝ) ^ 52 < 4 / 10000 := by norm_num

/-- Clause (2), small case `V ≤ 2323`: with `w = 1 + V/1250`,
`1/4 + (0.0004*V + 193)/1250 ≤ (41/100)*w`. -/
theorem block_contraction_small (V : ℝ) (hV : 0 ≤ V) (h : V ≤ 2323) :
    1 / 4 + (0.0004 * V + 193) / 1250 ≤ (41 / 100) * (1 + V / 1250) := by
  linarith

/-- Clause (2), large case `V > 2323`: with `w = 1 + V/1250`,
`1 + (0.0004*V + 193)/1250 ≤ (41/100)*w`. -/
theorem block_contraction_large (V : ℝ) (hV : 0 ≤ V) (h : 2323 < V) :
    1 + (0.0004 * V + 193) / 1250 ≤ (41 / 100) * (1 + V / 1250) := by
  linarith

/-- Clause (3): `52*194 + 1250/(14/100) ≤ 19017`. -/
theorem per_block_coeff : (52 : ℝ) * 194 + 1250 / (14 / 100) ≤ 19017 := by norm_num

/-- The exponent `gamma := (41/100)^(2/3)` (real power). -/
noncomputable def gamma : ℝ := (41 / 100 : ℝ) ^ (2 / 3 : ℝ)

theorem gamma_pos : 0 < gamma :=
  Real.rpow_pos_of_pos (by norm_num) _

theorem gamma_nonneg : 0 ≤ gamma := gamma_pos.le

/-- `gamma^3 = (41/100)^2`. -/
theorem gamma_cube : gamma ^ 3 = (41 / 100 : ℝ) ^ 2 := by
  unfold gamma
  have h : ((41 / 100 : ℝ) ^ (2 / 3 : ℝ)) ^ 3 = (41 / 100 : ℝ) ^ ((2 / 3 : ℝ) * 3) := by
    rw [← Real.rpow_natCast ((41 / 100 : ℝ) ^ (2 / 3 : ℝ)) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 41 / 100)]
    congr 1
  rw [h]
  have hexp : (2 / 3 : ℝ) * 3 = 2 := by norm_num
  rw [hexp, Real.rpow_two]

/-- `gamma ≤ 0.552`, from `gamma^3 = 0.1681 ≤ 0.168196 = 0.552^3`. -/
theorem gamma_le : gamma ≤ 0.552 := by
  by_contra hc
  push_neg at hc
  have hpos : (0 : ℝ) < gamma - 0.552 := sub_pos.mpr hc
  have e2 : gamma ^ 3 - (0.552 : ℝ) ^ 3
      = (gamma - 0.552) * (gamma ^ 2 + gamma * 0.552 + (0.552 : ℝ) ^ 2) := by ring
  have p2 : (0 : ℝ) < gamma ^ 3 - (0.552 : ℝ) ^ 3 := by
    rw [e2]
    apply mul_pos hpos
    nlinarith [gamma_nonneg, hc]
  rw [gamma_cube] at p2
  norm_num at p2

theorem one_sub_gamma_pos : (0 : ℝ) < 1 - gamma := by linarith [gamma_le]

theorem one_sub_gamma_ge : (0.448 : ℝ) ≤ 1 - gamma := by linarith [gamma_le]

/-- `sqrt(1-gamma) ≥ 0.66931`, since `0.66931^2 = 0.447975… ≤ 0.448 ≤ 1-gamma`. -/
theorem sqrt_one_sub_gamma_ge : (0.66931 : ℝ) ≤ Real.sqrt (1 - gamma) := by
  have h2 : (0.66931 : ℝ) ^ 2 ≤ 1 - gamma := by
    have h1 : (0.66931 : ℝ) ^ 2 ≤ 0.448 := by norm_num
    linarith [one_sub_gamma_ge]
  calc (0.66931 : ℝ) = Real.sqrt (0.66931 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ Real.sqrt (1 - gamma) := Real.sqrt_le_sqrt h2

/-- The allocation factor in inverse form: `(1-gamma)⁻¹ * (sqrt(1-gamma))⁻¹ ≤ 3.335`,
from `(1-gamma)*sqrt(1-gamma) ≥ 0.448*0.66931 = 0.29985088`. -/
theorem alloc_inv_le' : (1 - gamma)⁻¹ * (Real.sqrt (1 - gamma))⁻¹ ≤ 3.335 := by
  have hprod : (0.448 : ℝ) * 0.66931 ≤ (1 - gamma) * Real.sqrt (1 - gamma) :=
    mul_le_mul one_sub_gamma_ge sqrt_one_sub_gamma_ge (by norm_num)
      (le_of_lt one_sub_gamma_pos)
  have hle : ((1 - gamma) * Real.sqrt (1 - gamma))⁻¹ ≤ ((0.448 : ℝ) * 0.66931)⁻¹ :=
    inv_anti₀ (by norm_num) hprod
  have hnum : ((0.448 : ℝ) * 0.66931)⁻¹ ≤ 3.335 := by
    rw [← one_div ((0.448 : ℝ) * 0.66931), div_le_iff₀ (by norm_num)]
    norm_num
  calc (1 - gamma)⁻¹ * (Real.sqrt (1 - gamma))⁻¹
      = ((1 - gamma) * Real.sqrt (1 - gamma))⁻¹ := by rw [mul_inv]
    _ ≤ ((0.448 : ℝ) * 0.66931)⁻¹ := hle
    _ ≤ 3.335 := hnum

/-- Clause (4): `(1-gamma)^(-3/2) ≤ 3.335` (real power). -/
theorem alloc_inv_le : (1 - gamma) ^ (-3 / 2 : ℝ) ≤ 3.335 := by
  have heq : (1 - gamma) ^ (-3 / 2 : ℝ)
      = (1 - gamma)⁻¹ * (Real.sqrt (1 - gamma))⁻¹ := by
    rw [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num,
      Real.rpow_neg one_sub_gamma_pos.le,
      show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add one_sub_gamma_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_inv]
  rw [heq]
  exact alloc_inv_le'

/-- Clause (4): `sqrt(52) ≤ 7.212`. -/
theorem sqrt52_le : Real.sqrt 52 ≤ 7.212 := by
  calc Real.sqrt 52 ≤ Real.sqrt (7.212 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
    _ = 7.212 := Real.sqrt_sq (by norm_num)

/-- Clause (4): `21*sqrt(52)*19017*3.335 + 1 ≤ 9700000`. -/
theorem coeff_le : 21 * Real.sqrt 52 * 19017 * 3.335 + 1 ≤ 9700000 := by
  linarith [sqrt52_le]

/-- `(41/100)^j = gamma^j * sqrt(gamma^j)`, by squaring both sides:
both squares equal `gamma^(3j)`. -/
theorem pow41_eq (j : ℕ) : (41 / 100 : ℝ) ^ j = gamma ^ j * Real.sqrt (gamma ^ j) := by
  have e1 : ((41 / 100 : ℝ) ^ j) ^ 2 = gamma ^ (3 * j) := by
    rw [← pow_mul, show j * 2 = 2 * j by ring, pow_mul, ← gamma_cube, pow_mul]
  have e2 : (gamma ^ j * Real.sqrt (gamma ^ j)) ^ 2 = gamma ^ (3 * j) := by
    rw [mul_pow, Real.sq_sqrt (pow_nonneg gamma_nonneg j), ← pow_mul, ← pow_add]
    congr 1
    ring
  have hsq : (gamma ^ j * Real.sqrt (gamma ^ j)) ^ 2 = ((41 / 100 : ℝ) ^ j) ^ 2 :=
    e2.trans e1.symm
  have habs : |gamma ^ j * Real.sqrt (gamma ^ j)| = |(41 / 100 : ℝ) ^ j| := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hsq) with h | h
    · rw [h]
    · have h1 : (0 : ℝ) ≤ gamma ^ j * Real.sqrt (gamma ^ j) :=
        mul_nonneg (pow_nonneg gamma_nonneg j) (Real.sqrt_nonneg _)
      have h2 : (0 : ℝ) < (41 / 100 : ℝ) ^ j := by positivity
      rw [abs_of_nonneg h1, abs_of_pos h2]
      linarith
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg gamma_nonneg j) (Real.sqrt_nonneg _)),
    abs_of_nonneg (by positivity)] at habs
  exact habs.symm

/-- Geometric sum bound: `∑_{j<J} gamma^j ≤ (1-gamma)⁻¹`. -/
theorem geom_sum_le_gamma (J : ℕ) :
    ∑ j ∈ Finset.range J, gamma ^ j ≤ (1 - gamma)⁻¹ := by
  have hγ : gamma ≠ 1 := ne_of_lt (by linarith [gamma_le])
  have hpos : (0 : ℝ) < 1 - gamma := one_sub_gamma_pos
  rw [geom_sum_eq hγ J]
  have heq : (gamma ^ J - 1) / (gamma - 1) = (1 - gamma ^ J) / (1 - gamma) := by
    field_simp
    ring
  rw [heq, inv_eq_one_div]
  have hγJ : (0 : ℝ) ≤ gamma ^ J := pow_nonneg gamma_nonneg J
  gcongr
  linarith

/-- Per-term bound: the long-tail term at index `j` is at most the constant
times `gamma^j`, using `pow41_eq` to convert `(41/100)^j / sqrt(gamma^j) = gamma^j`. -/
theorem term_le (j : ℕ) (d : ℕ) (w0 massj longj : ℝ)
    (hd : 0 < (d : ℝ)) (hw0 : 0 ≤ w0)
    (hmass : massj ≤ 19017 * (41 / 100 : ℝ) ^ j * w0)
    (hlong : longj ≤ 21 * Real.sqrt (52 / ((d : ℝ) * ((1 - gamma) * gamma ^ j))) * massj) :
    longj ≤ (21 * Real.sqrt 52 * 19017 * w0 / (Real.sqrt d * Real.sqrt (1 - gamma))) * gamma ^ j := by
  have hγj : (0 : ℝ) < gamma ^ j := pow_pos gamma_pos j
  have hsd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr hd
  have hs1 : (0 : ℝ) < Real.sqrt (1 - gamma) := Real.sqrt_pos.mpr one_sub_gamma_pos
  have hsgj : (0 : ℝ) < Real.sqrt (gamma ^ j) := Real.sqrt_pos.mpr hγj
  have hsqrt : Real.sqrt (52 / ((d : ℝ) * ((1 - gamma) * gamma ^ j)))
      = Real.sqrt 52 / (Real.sqrt d * (Real.sqrt (1 - gamma) * Real.sqrt (gamma ^ j))) := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_mul hd.le,
      Real.sqrt_mul one_sub_gamma_pos.le]
  have h42 : (41 / 100 : ℝ) ^ j = gamma ^ j * Real.sqrt (gamma ^ j) := pow41_eq j
  have hfactor : (0 : ℝ) ≤ 21 * Real.sqrt (52 / ((d : ℝ) * ((1 - gamma) * gamma ^ j))) := by
    rw [hsqrt]
    positivity
  have hstep : longj ≤ 21 * Real.sqrt (52 / ((d : ℝ) * ((1 - gamma) * gamma ^ j)))
      * (19017 * (41 / 100 : ℝ) ^ j * w0) :=
    le_trans hlong (mul_le_mul_of_nonneg_left hmass hfactor)
  refine le_trans hstep (le_of_eq ?_)
  rw [hsqrt, h42]
  have hne1 : Real.sqrt (gamma ^ j) ≠ 0 := ne_of_gt hsgj
  have hne2 : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt hsd
  have hne3 : Real.sqrt (1 - gamma) ≠ 0 := ne_of_gt hs1
  field_simp

/-- Clause (5): the abstract block-renewal assembly. Hypotheses are exactly
those of the goal; `u` is recorded with the goal's per-step decay and initial
bound (it is not otherwise used, as in the goal), and `p`, `e` carry no
hypotheses in the goal and are omitted. -/
theorem assembly (u mass long : ℕ → ℝ) (blockProb w0 : ℝ) (d J : ℕ)
    (hd : 1 ≤ d) (hw0 : 0 ≤ w0)
    (_hu0 : u 0 ≤ w0)
    (_hu : ∀ j, u (j + 1) ≤ (41 / 100 : ℝ) * u j)
    (hmass : ∀ j, mass j ≤ 19017 * (41 / 100 : ℝ) ^ j * w0)
    (hlong : ∀ j, long j
      ≤ 21 * Real.sqrt (52 / ((d : ℝ) * ((1 - gamma) * gamma ^ j))) * mass j)
    (hblock : blockProb ≤ (41 / 100 : ℝ) ^ J * w0)
    (hJ : (41 / 100 : ℝ) ^ J ≤ 1 / Real.sqrt d) :
    blockProb + ∑ j ∈ Finset.range J, long j ≤ 9700000 * w0 / Real.sqrt d := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsd : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr hdR
  have hs1 : (0 : ℝ) < Real.sqrt (1 - gamma) := Real.sqrt_pos.mpr one_sub_gamma_pos
  set C : ℝ := 21 * Real.sqrt 52 * 19017 * w0 / (Real.sqrt d * Real.sqrt (1 - gamma)) with hCdef
  have hC : (0 : ℝ) ≤ C := by
    rw [hCdef]
    positivity
  have hterm : ∀ j, long j ≤ C * gamma ^ j := fun j =>
    term_le j d w0 (mass j) (long j) hdR hw0 (hmass j) (hlong j)
  have hsum : ∑ j ∈ Finset.range J, long j ≤ C * (1 - gamma)⁻¹ := by
    calc ∑ j ∈ Finset.range J, long j
        ≤ ∑ j ∈ Finset.range J, C * gamma ^ j :=
          Finset.sum_le_sum (fun j _ => hterm j)
      _ = C * ∑ j ∈ Finset.range J, gamma ^ j := by rw [Finset.mul_sum]
      _ ≤ C * (1 - gamma)⁻¹ := mul_le_mul_of_nonneg_left (geom_sum_le_gamma J) hC
  have hCbound : C * (1 - gamma)⁻¹ ≤ (21 * Real.sqrt 52 * 19017 * 3.335) * (w0 / Real.sqrt d) := by
    have heq : C * (1 - gamma)⁻¹
        = (21 * Real.sqrt 52 * 19017 * (w0 / Real.sqrt d))
          * ((1 - gamma)⁻¹ * (Real.sqrt (1 - gamma))⁻¹) := by
      rw [hCdef]
      have hne2 : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt hsd
      have hne3 : Real.sqrt (1 - gamma) ≠ 0 := ne_of_gt hs1
      field_simp
    have hbase : (0 : ℝ) ≤ 21 * Real.sqrt 52 * 19017 * (w0 / Real.sqrt d) := by
      apply mul_nonneg _ (div_nonneg hw0 hsd.le)
      positivity
    calc C * (1 - gamma)⁻¹
        = (21 * Real.sqrt 52 * 19017 * (w0 / Real.sqrt d))
          * ((1 - gamma)⁻¹ * (Real.sqrt (1 - gamma))⁻¹) := heq
      _ ≤ (21 * Real.sqrt 52 * 19017 * (w0 / Real.sqrt d)) * 3.335 :=
          mul_le_mul_of_nonneg_left alloc_inv_le' hbase
      _ = (21 * Real.sqrt 52 * 19017 * 3.335) * (w0 / Real.sqrt d) := by ring
  have hblock2 : blockProb ≤ w0 / Real.sqrt d := by
    calc blockProb ≤ (41 / 100 : ℝ) ^ J * w0 := hblock
      _ ≤ (1 / Real.sqrt d) * w0 := mul_le_mul_of_nonneg_right hJ hw0
      _ = w0 / Real.sqrt d := by rw [one_div, div_eq_mul_inv, mul_comm]
  calc blockProb + ∑ j ∈ Finset.range J, long j
      ≤ w0 / Real.sqrt d + (21 * Real.sqrt 52 * 19017 * 3.335) * (w0 / Real.sqrt d) :=
        add_le_add hblock2 (le_trans hsum hCbound)
    _ = (21 * Real.sqrt 52 * 19017 * 3.335 + 1) * (w0 / Real.sqrt d) := by ring
    _ ≤ 9700000 * (w0 / Real.sqrt d) :=
        mul_le_mul_of_nonneg_right coeff_le (div_nonneg hw0 hsd.le)
    _ = 9700000 * w0 / Real.sqrt d := by ring

end CollatzConjecture.BlockRenewalSurvival
