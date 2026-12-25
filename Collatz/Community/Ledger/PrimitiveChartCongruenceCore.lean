import Mathlib

/-!
# Primitive chart congruences to polynomial evaluation: abstract core

Part `lean-8f67aae2703f`.  Abstract integer core of the
algebraic-address step: if a representative `R` is congruent to a
root `s` of `f ∈ ℤ[X]` modulo `E = 3^e`, then `E ∣ |f(R)|`.
Also: a nonzero polynomial has finitely many integer roots, and
the cutoff premise `N ≤ A·j^μ·(M-N)` rearranges to the uniform
clock bound `N·(1 + A·j^μ) ≤ A·j^μ·M`.

Explicit remaining, not proved here: the `ℤ_[3]` identification
(`ξ` versus its integer representative), the
`WalletChartAlgebraicCut.cutoff` instantiation, and the imported
two-log estimate, toward isolating matched-donor failure on
algebraic addresses for `noDivergentOrbit` / `noNontrivialCycle`.
Collatz is not proved.
-/

namespace PrimitiveChartCongruenceCore

open Polynomial

/-- Polynomial evaluation respects congruence: `E ∣ R - s` implies
`E ∣ f(R) - f(s)`. -/
theorem dvd_eval_sub_of_dvd_sub (f : ℤ[X]) {E : ℕ} {R s : ℤ}
    (h : (E : ℤ) ∣ R - s) : (E : ℤ) ∣ f.eval R - f.eval s :=
  dvd_trans h (sub_dvd_eval_sub R s f)

/-- Algebraic-address step: if `s` is a root of `f` and
`R ≡ s (mod E)`, then `E ∣ f(R)` in `ℤ`. -/
theorem dvd_eval_of_root_congruent (f : ℤ[X]) {E : ℕ} {R s : ℤ}
    (hroot : f.eval s = 0) (hcong : (E : ℤ) ∣ R - s) :
    (E : ℤ) ∣ f.eval R := by
  have h := dvd_eval_sub_of_dvd_sub f hcong
  rwa [hroot, sub_zero] at h

/-- Natural form with `E = 3^e`: `3^e ∣ |f(R)|`. -/
theorem pow_three_dvd_natAbs_eval (f : ℤ[X]) {e : ℕ} {R s : ℤ}
    (hroot : f.eval s = 0) (hcong : ((3 ^ e : ℕ) : ℤ) ∣ R - s) :
    3 ^ e ∣ (f.eval R).natAbs := by
  obtain ⟨k, hk⟩ := dvd_eval_of_root_congruent f hroot hcong
  exact ⟨k.natAbs, by rw [hk]; simp [Int.natAbs_mul]⟩

/-- Congruence form: `R ≡ s [ZMOD E]` and `f(s) = 0` give
`f(R) ≡ 0 [ZMOD E]`. -/
theorem eval_modEq_zero_of_root (f : ℤ[X]) {E : ℕ} {R s : ℤ}
    (hroot : f.eval s = 0) (hcong : R ≡ s [ZMOD E]) :
    f.eval R ≡ 0 [ZMOD E] := by
  rw [Int.modEq_iff_dvd] at hcong
  have hcong' : (E : ℤ) ∣ R - s := by
    have h := Int.dvd_neg.mpr hcong
    rwa [neg_sub] at h
  rw [Int.modEq_iff_dvd]
  have h := dvd_eval_of_root_congruent f hroot hcong'
  simpa using Int.dvd_neg.mpr h

/-- Outside the finitely many natural roots: a nonzero polynomial
has only finitely many integer roots, so the exceptional set in
the cutoff statement is finite. -/
theorem finite_integer_roots {f : ℤ[X]} (hf : f ≠ 0) :
    {x : ℤ | f.eval x = 0}.Finite := by
  have h := f.finite_setOf_isRoot hf
  simpa [Polynomial.IsRoot] using h

theorem finite_natural_roots {f : ℤ[X]} (hf : f ≠ 0) :
    {n : ℕ | f.eval (n : ℤ) = 0}.Finite :=
  (finite_integer_roots hf).preimage
    (Set.injOn_of_injective (fun a b hab => by exact_mod_cast hab))

/-- Cutoff algebra: the premise `N ≤ A·j^μ·(M-N)` rearranges to
the uniform bound `N·(1 + A·j^μ) ≤ A·j^μ·M`. -/
theorem cutoff_rearrange {N M A j μ : ℝ}
    (h : N ≤ A * j ^ μ * (M - N)) :
    N * (1 + A * j ^ μ) ≤ A * j ^ μ * M := by
  have h' : N ≤ A * j ^ μ * M - A * j ^ μ * N := by
    have := h
    rw [mul_sub] at this
    exact this
  linarith [h']

/-- Hence, when the coefficient is positive, `N` is bounded by
the explicit ratio `A·j^μ·M / (1 + A·j^μ) < M`. -/
theorem cutoff_lt {N M A j μ : ℝ} (hA : 0 < A * j ^ μ)
    (hM : 0 < M) (h : N ≤ A * j ^ μ * (M - N)) : N < M := by
  have hbound := cutoff_rearrange h
  nlinarith [hbound, hA, hM]

end PrimitiveChartCongruenceCore
