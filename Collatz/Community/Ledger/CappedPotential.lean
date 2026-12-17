import Mathlib
import Collatz.Community.Ledger.PsiPruning

/- Capped-potential Psi pruning lemma (findings note n-0ce08fbcbc sec.1).
With `c = (log (3/2)) / (2 log 3)` and `k = 1 / (2 log 3)` (PsiPruning's
`cC`, `kK`, satisfying `c + k log 2 = 1/2` and `c = k log (3/2)`), cap the
height potential at `H0 = 1/c`: `f(H) = min (k log H) (k log H0)`. Proved:
the per-step bound `D_step <= c + f(H_before) - f(H_after)` for both step
letters, its telescoping over `r` steps, and the resulting bound
`D <= c*r + min (x'/2) (k log (1/c))` with `x' = log_3 H'_now`, improving
PsiPruning's uncapped `D <= c*r + k log H'_now`. The numeric cap value
`k log (1/c) = 0.769114...` is not asserted as a decimal equality. -/

namespace CollatzConjecture.CappedPotential

open CollatzConjecture.PsiPruning

/-- The cap height `H0 = 1/c`. -/
noncomputable def hcap : ℝ := 1 / cC

/-- Capped potential `f(H) = min (k log H) (k log H0)`. -/
noncomputable def fcap (H : ℝ) : ℝ := min (kK * Real.log H) (kK * Real.log hcap)

theorem cC_pos : 0 < cC := by
  unfold cC
  exact div_pos (Real.log_pos (by norm_num))
    (mul_pos (by norm_num) log3_pos)

theorem kK_pos : 0 < kK := by
  unfold kK
  exact div_pos (by norm_num) (mul_pos (by norm_num) log3_pos)

theorem cC_lt_one : cC < 1 := by
  have hlog : Real.log (3 / 2 : ℝ) < 2 * Real.log 3 := by
    have h1 : Real.log (3 / 2 : ℝ) < Real.log 9 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h2 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  unfold cC
  rw [div_lt_one (mul_pos (by norm_num) log3_pos)]
  exact hlog

theorem hcap_pos : 0 < hcap := by
  unfold hcap
  exact one_div_pos.mpr cC_pos

theorem hcap_gt_one : 1 < hcap := by
  unfold hcap
  exact one_lt_one_div cC_pos cC_lt_one

theorem fcap_le_cap (H : ℝ) : fcap H ≤ kK * Real.log hcap :=
  min_le_right _ _

theorem fcap_eq_min (H : ℝ) :
    fcap H = min (kK * Real.log H) (kK * Real.log (1 / cC)) := rfl

theorem fcap_nonneg {H : ℝ} (hH : 1 ≤ H) : 0 ≤ fcap H := by
  unfold fcap
  exact le_min (mul_nonneg kK_nonneg (Real.log_nonneg hH))
    (mul_nonneg kK_nonneg (Real.log_nonneg hcap_gt_one.le))

/-- Step inequality, halving case (`b = 0`): `1/H <= c + f(H) - f(H/2)`
for `H > 2`. -/
theorem step_down_cap {H : ℝ} (hH : 2 < H) :
    (1 : ℝ) / H ≤ cC + fcap H - fcap (H / 2) := by
  have hHpos : (0 : ℝ) < H := by linarith
  have hH2pos : (0 : ℝ) < H / 2 := by linarith
  by_cases hle : H ≤ hcap
  · have e1 : fcap H = kK * Real.log H := by
      unfold fcap
      apply min_eq_left
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hHpos hle) kK_nonneg
    have e2 : fcap (H / 2) = kK * Real.log (H / 2) := by
      unfold fcap
      apply min_eq_left
      have hle2 : H / 2 ≤ hcap := by linarith [hcap_pos]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hH2pos hle2) kK_nonneg
    rw [e1, e2, Real.log_div (ne_of_gt hHpos) (by norm_num)]
    have h5 : cC + kK * Real.log H - kK * (Real.log H - Real.log 2) = 1 / 2 := by
      linarith [c_add_k_log2]
    rw [h5]
    exact one_div_le_one_div_of_le (by norm_num) hH.le
  · have hgt : hcap < H := not_le.mp hle
    have e1 : fcap H = kK * Real.log hcap := by
      unfold fcap
      apply min_eq_right
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log hcap_pos hgt.le) kK_nonneg
    have hcaple : fcap (H / 2) ≤ kK * Real.log hcap := fcap_le_cap _
    have h1H : (1 : ℝ) / H < cC := by
      have hlt : (1 : ℝ) / H < 1 / hcap := one_div_lt_one_div_of_lt hcap_pos hgt
      have heq : (1 : ℝ) / hcap = cC := by
        show (1 : ℝ) / (1 / cC) = cC
        exact one_div_one_div _
      rwa [heq] at hlt
    rw [e1]
    linarith [h1H.le, hcaple]

/-- Step inequality, tripling case (`b = 1`): `0 <= c + f(H) - f(H * (3/2))`. -/
theorem step_up_cap {H : ℝ} (hH : 0 < H) :
    0 ≤ cC + fcap H - fcap (H * (3 / 2 : ℝ)) := by
  have hH32 : fcap (H * (3 / 2 : ℝ)) ≤ kK * Real.log (H * (3 / 2 : ℝ)) :=
    min_le_left _ _
  have hcap2 : fcap (H * (3 / 2 : ℝ)) ≤ kK * Real.log hcap := fcap_le_cap _
  have hlog : Real.log (H * (3 / 2 : ℝ)) = Real.log H + Real.log (3 / 2 : ℝ) :=
    Real.log_mul (ne_of_gt hH) (by norm_num)
  have hA : fcap (H * (3 / 2 : ℝ)) ≤ cC + kK * Real.log H := by
    calc fcap (H * (3 / 2 : ℝ)) ≤ kK * Real.log (H * (3 / 2 : ℝ)) := hH32
      _ = kK * Real.log (3 / 2 : ℝ) + kK * Real.log H := by rw [hlog]; ring
      _ = cC + kK * Real.log H := by rw [← c_eq_k_log32]
  have hB : fcap (H * (3 / 2 : ℝ)) ≤ cC + kK * Real.log hcap :=
    le_trans hcap2 (by linarith [cC_pos.le])
  have hfH : fcap H = min (kK * Real.log H) (kK * Real.log hcap) := rfl
  rw [hfH, sub_nonneg]
  rcases le_total (kK * Real.log H) (kK * Real.log hcap) with hc | hc
  · rw [min_eq_left hc]; exact hA
  · rw [min_eq_right hc]; exact hB

/-- Per-step capped bound, mirroring PsiPruning's `dstep_le`:
`D_step <= c + f(H_before) - f(H_after)`. -/
theorem dstep_le_cap {b : ℕ} {Hb Ha : ℝ} (hb : b = 0 ∨ b = 1) (hHb : 0 < Hb)
    (hrel : Ha = Hb * (3 : ℝ) ^ b / 2) (hsurv : 1 < Ha) :
    (if b = 0 then (1 : ℝ) / Hb else 0)
      ≤ cC + fcap Hb - fcap Ha := by
  rcases hb with rfl | rfl
  · have hHa : Ha = Hb / 2 := by
      rw [hrel]
      simp
    have hHb2 : (2 : ℝ) < Hb := by
      rw [hHa] at hsurv
      linarith
    rw [if_pos rfl, hHa]
    exact step_down_cap hHb2
  · have hHa : Ha = Hb * (3 / 2 : ℝ) := by
      rw [hrel]
      simp only [pow_one]
      ring
    rw [if_neg (by norm_num), hHa]
    exact step_up_cap hHb

/-- Telescoped capped bound: `D <= c*r + (f(H'_now) - f(H'_end))`. -/
theorem d_bound_cap {H' : ℕ → ℝ} {b : ℕ → ℕ} (r : ℕ)
    (hpos : ∀ t, 0 < H' t) (hb : ∀ t, b t = 0 ∨ b t = 1)
    (hrel : ∀ t, H' (t + 1) = H' t * (3 : ℝ) ^ (b t) / 2)
    (hsurv : ∀ t, 1 < H' (t + 1)) :
    (∑ t ∈ Finset.range r, if b t = 0 then (1 : ℝ) / H' t else 0)
      ≤ cC * r + (fcap (H' 0) - fcap (H' r)) := by
  have hstep : ∀ t ∈ Finset.range r,
      (if b t = 0 then (1 : ℝ) / H' t else 0)
        ≤ cC + (fcap (H' t) - fcap (H' (t + 1))) :=
    fun t _ => by
      have h := dstep_le_cap (hb t) (hpos t) (hrel t) (hsurv t)
      linarith [h]
  have htel : (∑ t ∈ Finset.range r, (fcap (H' t) - fcap (H' (t + 1))))
      = fcap (H' 0) - fcap (H' r) := by
    have h := Finset.sum_range_sub (fun t => fcap (H' t)) r
    have h2 : (∑ t ∈ Finset.range r, (fcap (H' t) - fcap (H' (t + 1))))
        = -(∑ t ∈ Finset.range r, (fcap (H' (t + 1)) - fcap (H' t))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun t _ => by ring)
    rw [h2, h]
    ring
  calc (∑ t ∈ Finset.range r, if b t = 0 then (1 : ℝ) / H' t else 0)
      ≤ ∑ t ∈ Finset.range r, (cC + (fcap (H' t) - fcap (H' (t + 1)))) :=
        Finset.sum_le_sum hstep
    _ = cC * r + (fcap (H' 0) - fcap (H' r)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, htel]
        simp only [nsmul_eq_mul]
        ring

/-- Telescoped capped bound in end-free form: `D <= c*r + f(H'_now)`. -/
theorem d_bound_cap' {H' : ℕ → ℝ} {b : ℕ → ℕ} (r : ℕ)
    (hpos : ∀ t, 0 < H' t) (hb : ∀ t, b t = 0 ∨ b t = 1)
    (hrel : ∀ t, H' (t + 1) = H' t * (3 : ℝ) ^ (b t) / 2)
    (hsurv : ∀ t, 1 < H' (t + 1)) (hH1 : 1 ≤ H' 0) :
    (∑ t ∈ Finset.range r, if b t = 0 then (1 : ℝ) / H' t else 0)
      ≤ cC * r + fcap (H' 0) := by
  have h1 := d_bound_cap r hpos hb hrel hsurv
  have hHr : (1 : ℝ) ≤ H' r := by
    cases r with
    | zero => exact hH1
    | succ t => exact (hsurv t).le
  have h2 : (0 : ℝ) ≤ fcap (H' r) := fcap_nonneg hHr
  linarith

theorem kK_log_eq (H : ℝ) : kK * Real.log H = Real.logb 3 H / 2 := by
  show (1 / (2 * Real.log 3)) * Real.log H = (Real.log H / Real.log 3) / 2
  field_simp [log3_ne]

/-- Corollary (c) in Psi notation: `D <= c*r + min (x'/2) (k log (1/c))`
with `x' = log_3 H'_now`. -/
theorem d_bound_cap_logb {H' : ℕ → ℝ} {b : ℕ → ℕ} (r : ℕ)
    (hpos : ∀ t, 0 < H' t) (hb : ∀ t, b t = 0 ∨ b t = 1)
    (hrel : ∀ t, H' (t + 1) = H' t * (3 : ℝ) ^ (b t) / 2)
    (hsurv : ∀ t, 1 < H' (t + 1)) (hH1 : 1 ≤ H' 0) :
    (∑ t ∈ Finset.range r, if b t = 0 then (1 : ℝ) / H' t else 0)
      ≤ cC * r + min (Real.logb 3 (H' 0) / 2) (kK * Real.log (1 / cC)) := by
  have h1 := d_bound_cap' r hpos hb hrel hsurv hH1
  rw [fcap_eq_min, kK_log_eq] at h1
  exact h1

end CollatzConjecture.CappedPotential
