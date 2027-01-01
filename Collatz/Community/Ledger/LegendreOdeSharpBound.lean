import Mathlib

/-!
# Sharp sup bound for solutions of the Legendre equation (generic)

If `B` is twice differentiable on `ℝ` with `(1 - x^2) B'' - 2 x B' + N B = 0`
(`N > 0`) and `|B (-x)| = |B x|`, then `|B u| ≤ |B 1|` for `u ∈ [-1, 1]`.
Proof: `f = B^2 + (1 - x^2) B'^2 / N` has `f' = 2 x B'^2 / N ≥ 0` on `[0,1]`,
so `B u ^ 2 ≤ f u ≤ f 1 = B 1 ^ 2`.  Also: the derivative of a finite
monomial sum `mono c e m`.
-/

namespace LegendreOdeSharpBound

open Finset

/-- A finite monomial sum `∑_{j<m} c j * x ^ e j`. -/
def mono (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range m, c j * x ^ e j

theorem hasDerivAt_mono (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) (x : ℝ) :
    HasDerivAt (mono c e m) (mono (fun j => c j * (e j : ℝ)) (fun j => e j - 1) m x) x := by
  unfold mono
  have h := HasDerivAt.sum (u := range m) (A := fun j y => c j * y ^ e j)
      (A' := fun j => c j * ((e j : ℝ) * x ^ (e j - 1))) (x := x)
      (fun j _ => (hasDerivAt_pow (e j) x).const_mul (c j))
  convert h using 1
  · ext y; simp [Finset.sum_apply]
  · apply sum_congr rfl
    intro j _
    ring

theorem continuous_mono (c : ℕ → ℝ) (e : ℕ → ℕ) (m : ℕ) : Continuous (mono c e m) := by
  unfold mono
  fun_prop

/-- Sharp bound from the Legendre ODE and even absolute value. -/
theorem abs_le_abs_one_of_ode {B B1 B2 : ℝ → ℝ} {N : ℝ} (hN : 0 < N)
    (hB : ∀ x, HasDerivAt B (B1 x) x) (hB1 : ∀ x, HasDerivAt B1 (B2 x) x)
    (hode : ∀ x, (1 - x ^ 2) * B2 x - 2 * x * B1 x + N * B x = 0)
    (hpar : ∀ x, |B (-x)| = |B x|) :
    ∀ u : ℝ, -1 ≤ u → u ≤ 1 → |B u| ≤ |B 1| := by
  set f : ℝ → ℝ := fun x => B x ^ 2 + (1 - x ^ 2) * B1 x ^ 2 / N with hf
  have hderiv : ∀ x, HasDerivAt f (2 * x * B1 x ^ 2 / N) x := by
    intro x
    have h1 := (hB x).pow 2
    have h2 := (hB1 x).pow 2
    have h3 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
      have := (hasDerivAt_pow 2 x).const_sub 1
      convert this using 1; simp
    have h4 := ((h3.mul h2).div_const N)
    have h5 := h1.add h4
    convert h5 using 1
    have hNne : N ≠ 0 := ne_of_gt hN
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    norm_num
    field_simp
    linear_combination (-B1 x) * hode x
  have hmono : MonotoneOn f (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (f' := fun x => 2 * x * B1 x ^ 2 / N)
    · exact fun x _ => (hderiv x).continuousAt.continuousWithinAt
    · intro x _; exact (hderiv x).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have : 0 ≤ x := le_of_lt hx.1
      positivity
  have key : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → |B u| ≤ |B 1| := by
    intro u h0 h1
    have hfu : f u ≤ f 1 := hmono ⟨h0, h1⟩ ⟨zero_le_one, le_refl _⟩ h1
    have hle : B u ^ 2 ≤ f u := by
      simp only [hf]
      have : 0 ≤ (1 - u ^ 2) * B1 u ^ 2 / N := by
        apply div_nonneg _ (le_of_lt hN)
        apply mul_nonneg _ (sq_nonneg _)
        nlinarith
      linarith
    have hf1 : f 1 = B 1 ^ 2 := by simp [hf]
    have : B u ^ 2 ≤ B 1 ^ 2 := by linarith
    exact sq_le_sq.mp this
  intro u hu1 hu2
  rcases le_total 0 u with h | h
  · exact key u h hu2
  · rw [← hpar u]
    exact key (-u) (by linarith) (by linarith)

end LegendreOdeSharpBound
