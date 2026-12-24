import Mathlib

/- Gamma averaging / Laplace bound: abstract core.
Staged slice of lean-59c77d74bfd0. The concrete gamma sequence, its
exponential form in the OFFgamma setting and the UF-mix identification
are NOT established here. This file proves: monotone window averages are
sandwiched by endpoint values; polynomial-factor pointwise equivalence
passes to window averages; and the Laplace/geometric tail bound
`∑ k in Ico K N, r^k ≤ r^K / (1 - r)` for `0 ≤ r < 1`. Collatz is not
proved; neither open step is discharged. -/

namespace CollatzConjecture.GammaAveragingCore

open Finset

/-- Monotone window average is at most the right endpoint value. -/
theorem window_sum_le {γ : ℕ → ℝ} (hmono : Monotone γ)
    {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Icc a b, γ k ≤ ((b + 1 - a : ℕ) : ℝ) * γ b := by
  calc ∑ k ∈ Icc a b, γ k ≤ ∑ _k ∈ Icc a b, γ b := by
        apply Finset.sum_le_sum
        intro k hk
        exact hmono (Finset.mem_Icc.mp hk).2
    _ = ((b + 1 - a : ℕ) : ℝ) * γ b := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp [nsmul_eq_mul]

/-- Monotone window average is at least the left endpoint value. -/
theorem window_sum_ge {γ : ℕ → ℝ} (hmono : Monotone γ)
    {a b : ℕ} (hab : a ≤ b) :
    ((b + 1 - a : ℕ) : ℝ) * γ a ≤ ∑ k ∈ Icc a b, γ k := by
  calc ((b + 1 - a : ℕ) : ℝ) * γ a = ∑ _k ∈ Icc a b, γ a := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp [nsmul_eq_mul]
    _ ≤ ∑ k ∈ Icc a b, γ k := by
        apply Finset.sum_le_sum
        intro k hk
        exact hmono (Finset.mem_Icc.mp hk).1

/-- Antitone window average is at most the left endpoint value
(the decaying-gamma case). -/
theorem window_sum_le_antitone {γ : ℕ → ℝ} (hanti : Antitone γ)
    {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Icc a b, γ k ≤ ((b + 1 - a : ℕ) : ℝ) * γ a := by
  calc ∑ k ∈ Icc a b, γ k ≤ ∑ _k ∈ Icc a b, γ a := by
        apply Finset.sum_le_sum
        intro k hk
        exact hanti (Finset.mem_Icc.mp hk).1
    _ = ((b + 1 - a : ℕ) : ℝ) * γ a := by
        rw [Finset.sum_const, Nat.card_Icc]
        simp [nsmul_eq_mul]

/-- Polynomial-factor equivalence passes to sums: if
`γ k ≤ P k * A k` pointwise with `A ≥ 0`, then the window sum of `γ`
is at most the window sum of `P * A`. -/
theorem window_sum_poly_le {γ A P : ℕ → ℝ} {a b : ℕ}
    (h : ∀ k, γ k ≤ P k * A k) :
    ∑ k ∈ Icc a b, γ k ≤ ∑ k ∈ Icc a b, P k * A k :=
  Finset.sum_le_sum fun k _ => h k

/-- Laplace tail bound, finite form: for `0 ≤ r < 1`,
`∑ k in Ico K N, r^k ≤ r^K / (1 - r)`. -/
theorem laplace_tail_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (K N : ℕ) :
    ∑ k ∈ Ico K N, r ^ k ≤ r ^ K / (1 - r) := by
  rcases le_or_gt N K with hNK | hKN
  · rw [Finset.Ico_eq_empty (by omega)]
    simp only [Finset.sum_empty]
    positivity
  · have hsum : ∑ k ∈ Ico K N, r ^ k =
        r ^ K * ∑ j ∈ range (N - K), r ^ j := by
      rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
    rw [hsum]
    have hgeom : ∑ j ∈ range (N - K), r ^ j ≤ 1 / (1 - r) := by
      rw [geom_sum_eq (ne_of_lt hr1)]
      have e : (r ^ (N - K) - 1) / (r - 1) =
          (1 - r ^ (N - K)) / (1 - r) := by
        rw [div_eq_div_iff (by linarith) (by linarith)]
        ring
      rw [e, div_le_div_iff_of_pos_right (by linarith : (0:ℝ) < 1 - r)]
      have hpow : 0 ≤ r ^ (N - K) := pow_nonneg hr0 _
      linarith
    calc r ^ K * ∑ j ∈ range (N - K), r ^ j
        ≤ r ^ K * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hgeom (pow_nonneg hr0 K)
      _ = r ^ K / (1 - r) := by ring

/-- Exponential-form corollary: a gamma sequence dominated by
`C * r^k` has Laplace tail at most `C * r^K / (1 - r)`. -/
theorem gamma_tail_le {γ : ℕ → ℝ} {C r : ℝ} (hC : 0 ≤ C)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hγ : ∀ k, γ k ≤ C * r ^ k) (K N : ℕ) :
    ∑ k ∈ Ico K N, γ k ≤ C * (r ^ K / (1 - r)) := by
  calc ∑ k ∈ Ico K N, γ k ≤ ∑ k ∈ Ico K N, C * r ^ k :=
        Finset.sum_le_sum fun k _ => hγ k
    _ = C * ∑ k ∈ Ico K N, r ^ k := by rw [Finset.mul_sum]
    _ ≤ C * (r ^ K / (1 - r)) :=
        mul_le_mul_of_nonneg_left (laplace_tail_le hr0 hr1 K N) hC

end CollatzConjecture.GammaAveragingCore
