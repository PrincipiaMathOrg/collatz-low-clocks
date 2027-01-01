import Mathlib

/-! [lean-g] ResidualDecomposition (thinking-g 053a).
Abstract finite lemmas, no census: for matrices Pb, R, a vector
linf (no stationarity assumed) and f, with D = Pb - R,
c_k = linf.(D R^k f), alpha_k = linf.(R^k f),
resid = linf Pb - linf, e_k = resid.(R^k f):
(1) c_k = (alpha_k - alpha_{k+1}) + e_k;
(2) finite triangle bound and, under an explicit geometric rate
    hypothesis on e_k -> eInf, sum |e_k| <= H|eInf| + C/(1-rate);
(3) finite linear-growth guard when e_k stays away from zero.
Abstract only; concrete Pb/R/linf, persistence, gamma, StepOnS
NOT established, instantiation open. -/

namespace ResidualDecomposition

open Finset

variable {ι : Type*} [Fintype ι]

def applyM (M : ι → ι → ℝ) (g : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, M i j * g j

def powApply (R : ι → ι → ℝ) : ℕ → (ι → ℝ) → (ι → ℝ)
  | 0, g => g
  | k + 1, g => applyM R (powApply R k g)

def pairing (v g : ι → ℝ) : ℝ := ∑ i, v i * g i

theorem pairing_applyM (v : ι → ℝ) (M : ι → ι → ℝ) (g : ι → ℝ) :
    pairing v (applyM M g)
      = pairing (fun j => ∑ i, v i * M i j) g := by
  simp only [pairing, applyM, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem residual_decomp (Pb R : ι → ι → ℝ) (linf f : ι → ℝ)
    (k : ℕ) :
    pairing linf (applyM (fun i j => Pb i j - R i j)
        (powApply R k f))
      = (pairing linf (powApply R k f)
          - pairing linf (powApply R (k + 1) f))
        + pairing (fun j => (∑ i, linf i * Pb i j) - linf j)
            (powApply R k f) := by
  have hD : applyM (fun i j => Pb i j - R i j) (powApply R k f)
      = fun i => applyM Pb (powApply R k f) i
          - applyM R (powApply R k f) i := by
    funext i
    simp only [applyM, sub_mul, Finset.sum_sub_distrib]
  rw [hD]
  have h1 : pairing linf
        (fun i => applyM Pb (powApply R k f) i
          - applyM R (powApply R k f) i)
      = pairing linf (applyM Pb (powApply R k f))
        - pairing linf (powApply R (k + 1) f) := by
    simp only [pairing, mul_sub, Finset.sum_sub_distrib, powApply]
  rw [h1, pairing_applyM]
  have h2 : pairing (fun j => (∑ i, linf i * Pb i j) - linf j)
        (powApply R k f)
      = pairing (fun j => ∑ i, linf i * Pb i j) (powApply R k f)
        - pairing linf (powApply R k f) := by
    simp only [pairing, sub_mul, Finset.sum_sub_distrib]
  rw [h2]
  ring

theorem sum_abs_c_le (Pb R : ι → ι → ℝ) (linf f : ι → ℝ)
    (H : ℕ) :
    ∑ k ∈ Finset.range H,
        |pairing linf (applyM (fun i j => Pb i j - R i j)
          (powApply R k f))|
      ≤ (∑ k ∈ Finset.range H,
          |pairing linf (powApply R k f)
            - pairing linf (powApply R (k + 1) f)|)
        + ∑ k ∈ Finset.range H,
          |pairing (fun j => (∑ i, linf i * Pb i j) - linf j)
            (powApply R k f)| := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [residual_decomp Pb R linf f k]
  exact abs_add_le _ _

theorem sum_abs_e_le_of_rate (e : ℕ → ℝ) (eInf C rate : ℝ)
    (hC : 0 ≤ C) (hrate0 : 0 ≤ rate) (hrate1 : rate < 1)
    (h : ∀ k, |e k - eInf| ≤ C * rate ^ k) (H : ℕ) :
    ∑ k ∈ Finset.range H, |e k|
      ≤ H * |eInf| + C / (1 - rate) := by
  have hterm : ∀ k ∈ Finset.range H,
      |e k| ≤ |eInf| + C * rate ^ k := by
    intro k _
    calc |e k| = |(e k - eInf) + eInf| := by ring_nf
      _ ≤ |e k - eInf| + |eInf| := abs_add_le _ _
      _ ≤ C * rate ^ k + |eInf| :=
          add_le_add_left (h k) _
      _ = |eInf| + C * rate ^ k := by ring
  calc ∑ k ∈ Finset.range H, |e k|
      ≤ ∑ k ∈ Finset.range H, (|eInf| + C * rate ^ k) :=
        Finset.sum_le_sum hterm
    _ = H * |eInf| + C * ∑ k ∈ Finset.range H, rate ^ k := by
        rw [Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ H * |eInf| + C / (1 - rate) := by
        apply add_le_add_right _ _
        rw [geom_sum_eq (ne_of_lt hrate1) H]
        have hpos : (0 : ℝ) < 1 - rate := by linarith
        have hnum : (1 : ℝ) - rate ^ H ≤ 1 := by
          have := pow_nonneg hrate0 H
          linarith
        have hgeom : C * ((rate ^ H - 1) / (rate - 1))
            = C * ((1 - rate ^ H) / (1 - rate)) := by
          congr 1
          rw [show (1 - rate ^ H) = -(rate ^ H - 1) by ring,
            show (1 - rate) = -(rate - 1) by ring, neg_div_neg_eq]
        rw [hgeom]
        calc C * ((1 - rate ^ H) / (1 - rate))
            ≤ C * (1 / (1 - rate)) := by
              apply mul_le_mul_of_nonneg_left _ hC
              have hmul := mul_le_mul_of_nonneg_right hnum
                (le_of_lt (inv_pos.mpr hpos))
              simpa [div_eq_mul_inv] using hmul
          _ = C / (1 - rate) := by ring

theorem abs_pairing_le_l1_mul [Nonempty ι] (v g : ι → ℝ) (M : ℝ)
    (hg : ∀ i, |g i| ≤ M) :
    |pairing v g| ≤ (∑ i, |v i|) * M := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (hg i0)
  calc |pairing v g| ≤ ∑ i, |v i * g i| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |v i| * M := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hg i) (abs_nonneg _)
    _ = (∑ i, |v i|) * M := (Finset.sum_mul ..).symm

theorem sum_abs_c_ge_guard (Pb R : ι → ι → ℝ) (linf f : ι → ℝ)
    (H : ℕ) (A eps eInf : ℝ)
    (hA : ∑ k ∈ Finset.range H,
        |pairing linf (powApply R k f)
          - pairing linf (powApply R (k + 1) f)| ≤ A)
    (he : ∀ k < H,
        |eInf| - eps
          ≤ |pairing (fun j => (∑ i, linf i * Pb i j) - linf j)
              (powApply R k f)|) :
    H * (|eInf| - eps) - A
      ≤ ∑ k ∈ Finset.range H,
          |pairing linf (applyM (fun i j => Pb i j - R i j)
            (powApply R k f))| := by
  have hterm : ∀ k ∈ Finset.range H,
      (|eInf| - eps)
          - |pairing linf (powApply R k f)
              - pairing linf (powApply R (k + 1) f)|
        ≤ |pairing linf (applyM (fun i j => Pb i j - R i j)
            (powApply R k f))| := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [residual_decomp Pb R linf f k]
    have hek := he k hk
    have htri : |pairing (fun j => (∑ i, linf i * Pb i j) - linf j)
            (powApply R k f)|
        ≤ |(pairing linf (powApply R k f)
              - pairing linf (powApply R (k + 1) f))
            + pairing (fun j => (∑ i, linf i * Pb i j) - linf j)
                (powApply R k f)|
          + |pairing linf (powApply R k f)
              - pairing linf (powApply R (k + 1) f)| := by
      have := abs_add_le
        ((pairing linf (powApply R k f)
            - pairing linf (powApply R (k + 1) f))
          + pairing (fun j => (∑ i, linf i * Pb i j) - linf j)
              (powApply R k f))
        (-(pairing linf (powApply R k f)
            - pairing linf (powApply R (k + 1) f)))
      rw [abs_neg] at this
      convert this using 2
      ring
    linarith
  calc H * (|eInf| - eps) - A
      ≤ (∑ k ∈ Finset.range H, (|eInf| - eps))
          - ∑ k ∈ Finset.range H,
            |pairing linf (powApply R k f)
              - pairing linf (powApply R (k + 1) f)| := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        linarith
    _ = ∑ k ∈ Finset.range H,
          ((|eInf| - eps)
            - |pairing linf (powApply R k f)
                - pairing linf (powApply R (k + 1) f)|) :=
        (Finset.sum_sub_distrib ..).symm
    _ ≤ ∑ k ∈ Finset.range H,
          |pairing linf (applyM (fun i j => Pb i j - R i j)
            (powApply R k f))| :=
        Finset.sum_le_sum hterm

end ResidualDecomposition
