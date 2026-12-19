import Mathlib

/-! Kappa split and Parseval diagonal benchmark (Q = 2187, W = 1820).

Finite core from note n-16ad0f186e: weighted kappa split for complex
amplitudes, exact coherence identity, and Parseval for the length-`W`
interval Dirichlet kernel over `Z/Q`.  Tabulated numeric bounds for
individual `|D_W(ξ)|^2` and caller instantiation are separate links. -/
namespace CollatzConjecture.KappaSplitParseval

open Finset Complex
open scoped ComplexConjugate

/-- Weighted kappa split: `∑ w|A+R|^2 ≤ 2∑ w|A|^2 + 2∑ w|R|^2`. -/
theorem kappa_split {ι : Type*} (s : Finset ι) (w : ι → ℝ) (A R : ι → ℂ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, w i * ‖A i + R i‖ ^ 2
      ≤ 2 * (∑ i ∈ s, w i * ‖A i‖ ^ 2) + 2 * (∑ i ∈ s, w i * ‖R i‖ ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  have h1 : ‖A i + R i‖ ^ 2 ≤ 2 * ‖A i‖ ^ 2 + 2 * ‖R i‖ ^ 2 := by
    have h := norm_add_le (A i) (R i)
    have h2 : (‖A i‖ + ‖R i‖) ^ 2 ≤ 2 * ‖A i‖ ^ 2 + 2 * ‖R i‖ ^ 2 := by
      nlinarith [sq_nonneg (‖A i‖ - ‖R i‖)]
    nlinarith [h, h2, norm_nonneg (A i + R i), norm_nonneg (A i), norm_nonneg (R i)]
  calc w i * ‖A i + R i‖ ^ 2
      ≤ w i * (2 * ‖A i‖ ^ 2 + 2 * ‖R i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (hw i hi)
    _ = 2 * (w i * ‖A i‖ ^ 2) + 2 * (w i * ‖R i‖ ^ 2) := by ring

/-- Exact coherence identity:
`|A+R|^2 = |A|^2 + |R|^2 + 2 Re(A * conj R)`. -/
theorem coherence (A R : ℂ) :
    ‖A + R‖ ^ 2 = ‖A‖ ^ 2 + ‖R‖ ^ 2 + 2 * (A * conj R).re := by
  have h1 : ‖A + R‖ ^ 2 = Complex.normSq (A + R) :=
    (Complex.normSq_eq_norm_sq _).symm
  have h2 : ‖A‖ ^ 2 = Complex.normSq A := (Complex.normSq_eq_norm_sq _).symm
  have h3 : ‖R‖ ^ 2 = Complex.normSq R := (Complex.normSq_eq_norm_sq _).symm
  rw [h1, h2, h3, Complex.normSq_add]

/-- Joint-at-`D` iff separate-at-`D` plus coherence bound, pure form:
if `∑w|A|^2 + ∑w|R|^2 ≤ D` and coherence `∑ 2w Re(A conj R) ≤ 0`
then joint `≤ D`; conversely joint `≤ D` with coherence `≥ 0` gives
separate `≤ D`. -/
theorem joint_le_of_separate {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (A R : ι → ℂ) {D : ℝ}
    (hsep : (∑ i ∈ s, w i * ‖A i‖ ^ 2) + (∑ i ∈ s, w i * ‖R i‖ ^ 2) ≤ D)
    (hcoh : ∑ i ∈ s, 2 * w i * (A i * conj (R i)).re ≤ 0) :
    ∑ i ∈ s, w i * ‖A i + R i‖ ^ 2 ≤ D := by
  have hid : ∑ i ∈ s, w i * ‖A i + R i‖ ^ 2
      = ((∑ i ∈ s, w i * ‖A i‖ ^ 2) + (∑ i ∈ s, w i * ‖R i‖ ^ 2))
        + ∑ i ∈ s, 2 * w i * (A i * conj (R i)).re := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [coherence]; ring
  rw [hid]; linarith

/-- Length-`W` interval Dirichlet kernel over `Z/Q` at frequency `ξ`. -/
noncomputable def dirichlet (Q W ξ : ℕ) : ℂ :=
  ∑ n ∈ range W, Complex.exp (2 * Real.pi * Complex.I * (n * ξ : ℕ) / Q)

private theorem exp_pow_Q (Q : ℕ) (hQ : 0 < Q) :
    (Complex.exp (2 * Real.pi * Complex.I / Q)) ^ Q = 1 := by
  rw [← Complex.exp_nat_mul]
  have : (Q : ℂ) * (2 * Real.pi * Complex.I / Q) = 2 * Real.pi * Complex.I := by
    field_simp [ne_of_gt hQ]
  rw [this]
  exact Complex.exp_two_pi_mul_I

theorem parseval (Q W : ℕ) (hQ : 0 < Q) (hW : W ≤ Q) :
    ∑ ξ ∈ range Q, ‖dirichlet Q W ξ‖ ^ 2 = Q * W := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / Q) with hζ
  have hζQ : ζ ^ Q = 1 := exp_pow_Q Q hQ
  have hterm : ∀ n ξ : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (n * ξ : ℕ) / Q) = ζ ^ (n * ξ) := by
    intro n ξ
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp [ne_of_gt hQ]
  have hconj : ∀ m ξ : ℕ,
      conj (Complex.exp (2 * Real.pi * Complex.I * (m * ξ : ℕ) / Q))
        = ζ ^ (-(m * ξ : ℕ) : ℤ) := by
    intro m ξ
    rw [hterm m ξ]
    rw [map_pow]
    have hζconj : conj ζ = ζ ^ (-1 : ℤ) := by
      rw [hζ]
      rw [show conj (Complex.exp (2 * Real.pi * Complex.I / Q))
          = Complex.exp (-(2 * Real.pi * Complex.I / Q)) by
        apply Complex.ext <;>
          simp [Complex.exp_re, Complex.exp_im, Real.cos_neg, Real.sin_neg]]
      rw [zpow_neg_one, ← Complex.exp_neg]
    rw [hζconj, ← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    ring
  -- inner geometric sum
  have hinner : ∀ n m : ℕ, n < W → m < W →
      ∑ ξ ∈ range Q, (ζ ^ ((n : ℤ) - m)) ^ ξ = if n = m then Q else 0 := by
    intro n m hn hm
    by_cases hnm : n = m
    · subst hnm
      simp
    · rw [if_neg hnm]
      set ω : ℂ := ζ ^ ((n : ℤ) - m) with hω
      have hωQ : ω ^ Q = 1 := by
        rw [hω, ← zpow_natCast, ← zpow_mul, mul_comm ((n : ℤ) - m) (Q : ℤ),
          zpow_mul, zpow_natCast, hζQ, one_zpow]
      have hω1 : ω ≠ 1 := by
        intro hωeq
        have hexp : Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) - m) / Q) = 1 := by
          have : ω = Complex.exp (2 * Real.pi * Complex.I * ((n : ℤ) - m) / Q) := by
            rw [hω, hζ, ← Complex.exp_int_mul]
            congr 1
            push_cast
            field_simp [ne_of_gt hQ]
          rw [this] at hωeq
          exact hωeq
        rw [Complex.exp_eq_one_iff] at hexp
        obtain ⟨k, hk⟩ := hexp
        have hQ' : (Q : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hQ
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero]
        have hd : ((n : ℤ) - m : ℂ) = k * Q := by
          have h2 := hk
          rw [div_eq_iff hQ'] at h2
          apply mul_left_cancel₀ hpi
          linear_combination h2
        have hdvd : (Q : ℤ) ∣ (n : ℤ) - m := by
          use k
          have hd' : (n : ℤ) - m = k * Q := by exact_mod_cast hd
          rw [hd']; ring
        have hlt : |(n : ℤ) - m| < Q := by
          have hn' : (n : ℤ) < Q := by exact_mod_cast lt_of_lt_of_le hn hW
          have hm' : (m : ℤ) < Q := by exact_mod_cast lt_of_lt_of_le hm hW
          rw [abs_sub_lt_iff]
          constructor <;> omega
        have hzero : (n : ℤ) - m = 0 :=
          Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by omega)
        apply hnm
        omega
      have hgeom := geom_sum_mul ω Q
      rw [hωQ] at hgeom
      simp at hgeom
      rcases hgeom with h | h
      · exact h
      · exact absurd h (sub_ne_zero.mpr hω1)
  -- expand norm squared and swap sums
  have hexpand : ∀ ξ : ℕ, (‖dirichlet Q W ξ‖ ^ 2 : ℝ)
      = (∑ n ∈ range W, ∑ m ∈ range W, (ζ ^ ((n : ℤ) - m)) ^ ξ).re := by
    intro ξ
    have hD : dirichlet Q W ξ = ∑ n ∈ range W, ζ ^ (n * ξ) := by
      unfold dirichlet
      apply Finset.sum_congr rfl
      intro n _
      exact hterm n ξ
    have hDc : conj (dirichlet Q W ξ)
        = ∑ m ∈ range W, ζ ^ (-(m * ξ : ℕ) : ℤ) := by
      unfold dirichlet
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro m _
      exact hconj m ξ
    have hnorm : (‖dirichlet Q W ξ‖ ^ 2 : ℝ)
        = (dirichlet Q W ξ * conj (dirichlet Q W ξ)).re := by
      have hcc : dirichlet Q W ξ * conj (dirichlet Q W ξ)
          = ((‖dirichlet Q W ξ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hcc]
      simp [← Complex.ofReal_pow]
    rw [hnorm, hDc, hD, Finset.sum_mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro m _
    have hζne : ζ ≠ 0 := by
      intro hζ0
      have hnormζ : ‖ζ‖ = 1 := by
        rw [hζ]
        simp [Complex.norm_exp]
      rw [hζ0] at hnormζ
      simp at hnormζ
    calc ζ ^ (n * ξ) * ζ ^ (-(m * ξ : ℕ) : ℤ)
        = ζ ^ (((n : ℤ) - m) * ξ) := by
          rw [← zpow_natCast, ← zpow_add₀ hζne]
          congr 1
          push_cast
          ring
      _ = (ζ ^ ((n : ℤ) - m)) ^ ξ := by
          rw [zpow_mul, zpow_natCast]
  rw [Finset.sum_congr rfl (fun ξ _ => hexpand ξ)]
  rw [← Complex.re_sum]
  have hswap : ∑ ξ ∈ range Q, ∑ n ∈ range W, ∑ m ∈ range W,
        (ζ ^ ((n : ℤ) - m)) ^ ξ
      = ∑ n ∈ range W, ∑ m ∈ range W, ∑ ξ ∈ range Q,
        (ζ ^ ((n : ℤ) - m)) ^ ξ := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    exact Finset.sum_comm
  rw [hswap]
  have hdiag : ∑ n ∈ range W, ∑ m ∈ range W,
        (∑ ξ ∈ range Q, (ζ ^ ((n : ℤ) - m)) ^ ξ) = Q * W := by
    rw [Finset.sum_congr rfl (g := fun n => ∑ m ∈ range W,
      (if n = m then (Q : ℂ) else 0)) (by
      intro n hn
      apply Finset.sum_congr rfl
      intro m hm
      rw [hinner n m (Finset.mem_range.mp hn) (Finset.mem_range.mp hm)]
      split <;> simp)]
    simp only [Finset.sum_ite_eq, Finset.mem_range]
    rw [Finset.sum_congr rfl (fun x hx => if_pos (Finset.mem_range.mp hx)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hdiag]
  simp [Complex.ofReal_mul]

/-- Specialization `Q = 2187`, `W = 1820`: sum is `3980340`. -/
theorem parseval_2187_1820 :
    ∑ ξ ∈ range 2187, ‖dirichlet 2187 1820 ξ‖ ^ 2 = 3980340 := by
  have h := parseval 2187 1820 (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end CollatzConjecture.KappaSplitParseval
