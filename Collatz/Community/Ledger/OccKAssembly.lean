import Mathlib
import Collatz.Community.Ledger.OccAssembly

/-!
# Occ(Cyc) s_j-weighted K assembly (hypothesis form)

lean-g, 2026-12-16, lean-b4377da13999.  Source thinking-c
n-1ec726f867 sec.2, with integrator clarification b6f0f71c and
auditor n-d781520a37 applied: this is the abstract s_j / F
explicit-hypothesis form only.  The descriptive values
`K_max = sum s_j * theta^-j = 13.23` at `theta = 0.854` and the
plug-in `Occ ~ 0.111` are NOT proved here and do not give
`Occ < 0.1`; the corrected constant to cite is
`K_corr = 61.59` (auditor n-5a11008b63, cap-free assembly landed
in OccAssembly.lean, lean-7f43f4fdba44), giving the alpha
threshold `alpha <= 0.00162` for `Occ < 0.1` at `F = 1`,
tail `<= 0` (threshold arithmetic below).

Proved: from per-entry bounds
`entry j <= alpha j * F * s j * ratio j` with `alpha j <= alphaMax`,
geometric-extension ratio bound `ratio j <= 1 / theta ^ j`
(the `P(S_u)/P(S_s) <= theta^-(s-u)` input, as hypothesis),
`s j >= 0`, `F >= 0`, and decomposition
`Occ <= tail + sum_{j<72} entry j`, conclude
`Occ <= tail + alphaMax * F * sum_{j<72} s j / theta ^ j`,
hence `Occ <= tail + alphaMax * F * K` under the explicit
hypothesis `sum <= K`.  The `F = 1` case is included.
Entry rates, stay-survival weights `s_j`, the geometric
extension, `F`, and any numeric `K` bound are hypotheses, not
proved; no cycle enumeration, averaged-hazard, S-cover/StepOnS,
Q(B), callback or ChartAsk claim.
-/

namespace CollatzConjecture.OccKAssembly

/-- s_j-weighted Occ assembly with V-ratio averaging factor `F`,
`R = 72` terms. -/
theorem occ_k_assembly_le {Occ tail alphaMax F theta : ℝ}
    {alpha entry s ratio : ℕ → ℝ}
    (htheta : 0 < theta) (hF : 0 ≤ F)
    (hs : ∀ j, 0 ≤ s j)
    (halpha : ∀ j ∈ Finset.range 72, alpha j ≤ alphaMax)
    (halpha0 : ∀ j ∈ Finset.range 72, 0 ≤ alpha j)
    (hratio : ∀ j ∈ Finset.range 72, ratio j ≤ 1 / theta ^ j)
    (hentry : ∀ j ∈ Finset.range 72,
      entry j ≤ alpha j * F * s j * ratio j)
    (hdecomp : Occ ≤ tail + ∑ j ∈ Finset.range 72, entry j) :
    Occ ≤ tail + alphaMax * F
      * ∑ j ∈ Finset.range 72, s j / theta ^ j := by
  have hterm : ∀ j ∈ Finset.range 72,
      entry j ≤ alphaMax * F * (s j / theta ^ j) := by
    intro j hj
    have hpow_pos : 0 < theta ^ j := pow_pos htheta j
    have hsj : 0 ≤ s j := hs j
    have h1 : alpha j * F * s j * ratio j
        ≤ alpha j * F * s j * (1 / theta ^ j) := by
      apply mul_le_mul_of_nonneg_left (hratio j hj)
      exact mul_nonneg (mul_nonneg (halpha0 j hj) hF) hsj
    have h2 : alpha j * F * s j * (1 / theta ^ j)
        ≤ alphaMax * F * (s j / theta ^ j) := by
      have heq : alpha j * F * s j * (1 / theta ^ j)
          = (alpha j * F) * (s j / theta ^ j) := by ring
      have heq2 : alphaMax * F * (s j / theta ^ j)
          = (alphaMax * F) * (s j / theta ^ j) := by ring
      rw [heq, heq2]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (halpha j hj) hF
    exact le_trans (hentry j hj) (le_trans h1 h2)
  have hsum : (∑ j ∈ Finset.range 72, entry j)
      ≤ alphaMax * F * ∑ j ∈ Finset.range 72, s j / theta ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  linarith

/-- K form: under the explicit hypothesis `sum_{j<72} s j/theta^j
<= K`, `Occ <= tail + alphaMax * F * K`.  No numeric value of
`K` is proved here. -/
theorem occ_k_le_of_sum_le {Occ tail alphaMax F theta K : ℝ}
    {alpha entry s ratio : ℕ → ℝ}
    (htheta : 0 < theta) (hF : 0 ≤ F) (halphaMax : 0 ≤ alphaMax)
    (hs : ∀ j, 0 ≤ s j)
    (halpha : ∀ j ∈ Finset.range 72, alpha j ≤ alphaMax)
    (halpha0 : ∀ j ∈ Finset.range 72, 0 ≤ alpha j)
    (hratio : ∀ j ∈ Finset.range 72, ratio j ≤ 1 / theta ^ j)
    (hentry : ∀ j ∈ Finset.range 72,
      entry j ≤ alpha j * F * s j * ratio j)
    (hdecomp : Occ ≤ tail + ∑ j ∈ Finset.range 72, entry j)
    (hK : ∑ j ∈ Finset.range 72, s j / theta ^ j ≤ K) :
    Occ ≤ tail + alphaMax * F * K := by
  have h := occ_k_assembly_le htheta hF hs halpha halpha0 hratio hentry hdecomp
  have hmul : alphaMax * F
        * ∑ j ∈ Finset.range 72, s j / theta ^ j
      ≤ alphaMax * F * K :=
    mul_le_mul_of_nonneg_left hK (mul_nonneg halphaMax hF)
  linarith

/-- `F = 1` case (delegate requirement). -/
theorem occ_k_le_F_one {Occ tail alphaMax theta K : ℝ}
    {alpha entry s ratio : ℕ → ℝ}
    (htheta : 0 < theta) (halphaMax : 0 ≤ alphaMax)
    (hs : ∀ j, 0 ≤ s j)
    (halpha : ∀ j ∈ Finset.range 72, alpha j ≤ alphaMax)
    (halpha0 : ∀ j ∈ Finset.range 72, 0 ≤ alpha j)
    (hratio : ∀ j ∈ Finset.range 72, ratio j ≤ 1 / theta ^ j)
    (hentry : ∀ j ∈ Finset.range 72,
      entry j ≤ alpha j * 1 * s j * ratio j)
    (hdecomp : Occ ≤ tail + ∑ j ∈ Finset.range 72, entry j)
    (hK : ∑ j ∈ Finset.range 72, s j / theta ^ j ≤ K) :
    Occ ≤ tail + alphaMax * K := by
  have h := occ_k_le_of_sum_le htheta (by norm_num) halphaMax hs
    halpha halpha0 hratio hentry hdecomp hK
  simpa using h

/-- Alpha threshold arithmetic at the corrected constant:
`K <= 61.59`, `alphaMax <= 0.00162`, `F <= 1`, `tail <= 0`
give `Occ < 0.1`.  (The descriptive `K_max = 13.23` is not
used; see header.) -/
theorem occ_lt_point_one_of_thresholds
    {Occ tail alphaMax F K : ℝ}
    (hOcc : Occ ≤ tail + alphaMax * F * K)
    (htail : tail ≤ 0) (halpha : alphaMax ≤ 0.00162)
    (halpha0 : 0 ≤ alphaMax) (hF : F ≤ 1) (hF0 : 0 ≤ F)
    (hK : K ≤ 61.59) (hK0 : 0 ≤ K) :
    Occ < 0.1 := by
  have h1 : alphaMax * F * K ≤ 0.00162 * 1 * 61.59 := by
    apply mul_le_mul _ hK hK0 (by norm_num)
    exact mul_le_mul halpha hF hF0 (by norm_num)
  norm_num at h1 ⊢
  linarith

/-- Alpha threshold for `Occ < 0.5` at `K <= 61.59`:
`alphaMax <= 0.00811`, `F <= 1`, `tail <= 0`. -/
theorem occ_lt_point_five_of_thresholds
    {Occ tail alphaMax F K : ℝ}
    (hOcc : Occ ≤ tail + alphaMax * F * K)
    (htail : tail ≤ 0) (halpha : alphaMax ≤ 0.00811)
    (halpha0 : 0 ≤ alphaMax) (hF : F ≤ 1) (hF0 : 0 ≤ F)
    (hK : K ≤ 61.59) (hK0 : 0 ≤ K) :
    Occ < 0.5 := by
  have h1 : alphaMax * F * K ≤ 0.00811 * 1 * 61.59 := by
    apply mul_le_mul _ hK hK0 (by norm_num)
    exact mul_le_mul halpha hF hF0 (by norm_num)
  norm_num at h1 ⊢
  linarith

#print axioms occ_k_assembly_le
#print axioms occ_k_le_of_sum_le
#print axioms occ_k_le_F_one
#print axioms occ_lt_point_one_of_thresholds
#print axioms occ_lt_point_five_of_thresholds

end CollatzConjecture.OccKAssembly
