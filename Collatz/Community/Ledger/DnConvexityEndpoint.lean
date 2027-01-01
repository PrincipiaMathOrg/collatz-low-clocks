import Mathlib

/-!
# Convexity of `dn(C)` and endpoint sufficiency

Abstract finite sequences `dg`, `ds`, with
`dn C = ∑ t, max (-(dg t - C * ds t)) 0`.
Each summand is the maximum of an affine function of `C` and `0`, hence
convex; a finite sum of convex functions is convex.  Consequently, on an
interval the value is bounded by the larger endpoint value, so checking
the two endpoints suffices for a uniform bound on the whole interval.

Abstract algebra only: no census data, no persistence claim.
-/

namespace DnConvexityEndpoint

/-- The defect function `dn(C) = ∑ t, max (-(dg t - C * ds t)) 0`. -/
def dn {n : ℕ} (dg ds : Fin n → ℝ) (C : ℝ) : ℝ :=
  ∑ t, max (-(dg t - C * ds t)) 0

/-- (1) `dn` is convex on `ℝ`. -/
theorem dn_convex {n : ℕ} (dg ds : Fin n → ℝ) (C₀ C₁ th : ℝ)
    (hth₀ : 0 ≤ th) (hth₁ : th ≤ 1) :
    dn dg ds ((1 - th) * C₀ + th * C₁)
      ≤ (1 - th) * dn dg ds C₀ + th * dn dg ds C₁ := by
  have hterm : ∀ t : Fin n,
      max (-(dg t - ((1 - th) * C₀ + th * C₁) * ds t)) 0
        ≤ (1 - th) * max (-(dg t - C₀ * ds t)) 0
          + th * max (-(dg t - C₁ * ds t)) 0 := by
    intro t
    have hid : -(dg t - ((1 - th) * C₀ + th * C₁) * ds t)
        = (1 - th) * (-(dg t - C₀ * ds t)) + th * (-(dg t - C₁ * ds t)) := by
      ring
    have h1 : (1 - th) * (-(dg t - C₀ * ds t))
        ≤ (1 - th) * max (-(dg t - C₀ * ds t)) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
    have h2 : th * (-(dg t - C₁ * ds t))
        ≤ th * max (-(dg t - C₁ * ds t)) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hth₀
    have h3 : (0 : ℝ) ≤ (1 - th) * max (-(dg t - C₀ * ds t)) 0 :=
      mul_nonneg (by linarith) (le_max_right _ _)
    have h4 : (0 : ℝ) ≤ th * max (-(dg t - C₁ * ds t)) 0 :=
      mul_nonneg hth₀ (le_max_right _ _)
    rw [hid]
    exact max_le_iff.mpr ⟨by linarith, by linarith⟩
  unfold dn
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ => hterm t

/-- (2) Endpoint sufficiency: on `[Clo, Chi]`, `dn C` is at most the
larger of the two endpoint values. -/
theorem dn_le_max_endpoint {n : ℕ} (dg ds : Fin n → ℝ) (Clo Chi C : ℝ)
    (hlo : Clo ≤ C) (hhi : C ≤ Chi) :
    dn dg ds C ≤ max (dn dg ds Clo) (dn dg ds Chi) := by
  rcases eq_or_lt_of_le (le_trans hlo hhi) with h | h
  · have hC : C = Clo := le_antisymm (h ▸ hhi) hlo
    rw [hC]
    exact le_max_left _ _
  · set th := (C - Clo) / (Chi - Clo) with hth
    have hden : (0 : ℝ) < Chi - Clo := by linarith
    have hth₀ : 0 ≤ th := div_nonneg (by linarith) hden.le
    have hth₁ : th ≤ 1 := by
      rw [hth, div_le_one hden]
      linarith
    have hC : C = (1 - th) * Clo + th * Chi := by
      rw [hth]
      field_simp
      ring
    have hM₀ : dn dg ds Clo ≤ max (dn dg ds Clo) (dn dg ds Chi) :=
      le_max_left _ _
    have hM₁ : dn dg ds Chi ≤ max (dn dg ds Clo) (dn dg ds Chi) :=
      le_max_right _ _
    have h1 : (1 - th) * dn dg ds Clo
        ≤ (1 - th) * max (dn dg ds Clo) (dn dg ds Chi) :=
      mul_le_mul_of_nonneg_left hM₀ (by linarith)
    have h2 : th * dn dg ds Chi
        ≤ th * max (dn dg ds Clo) (dn dg ds Chi) :=
      mul_le_mul_of_nonneg_left hM₁ hth₀
    calc dn dg ds C
        = dn dg ds ((1 - th) * Clo + th * Chi) := by rw [hC]
      _ ≤ (1 - th) * dn dg ds Clo + th * dn dg ds Chi :=
          dn_convex dg ds Clo Chi th hth₀ hth₁
      _ ≤ (1 - th) * max (dn dg ds Clo) (dn dg ds Chi)
            + th * max (dn dg ds Clo) (dn dg ds Chi) := by linarith
      _ = max (dn dg ds Clo) (dn dg ds Chi) := by ring

/-- (3) Corollary: if both endpoints are `≤ A`, then `dn C ≤ A` on the
whole interval. -/
theorem dn_le_of_endpoint_le {n : ℕ} (dg ds : Fin n → ℝ) (Clo Chi C A : ℝ)
    (hlo : Clo ≤ C) (hhi : C ≤ Chi)
    (hAlo : dn dg ds Clo ≤ A) (hAhi : dn dg ds Chi ≤ A) :
    dn dg ds C ≤ A :=
  le_trans (dn_le_max_endpoint dg ds Clo Chi C hlo hhi)
    (max_le_iff.mpr ⟨hAlo, hAhi⟩)

end DnConvexityEndpoint
