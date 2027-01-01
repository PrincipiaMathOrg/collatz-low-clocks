import Mathlib

/-!
Correlated-channel hedging weight + pilot regret algebra
(lean-652ad4ed50ca, thinking-f; audit of n-3e3241aea9 / n-bb3ea9ade3).
Abstract algebra only: persistence is NOT established and no census
or route object is identified.

V(w) = w^2 s1^2 + (1-w)^2 s2^2 + 2 w (1-w) rho s1 s2,
D = s1^2 + s2^2 - 2 rho s1 s2,  w* = (s2^2 - rho s1 s2) / D.
(1) V(w) - V(w*) = D (w - w*)^2 when D > 0.
(2) w* > 1 iff rho > s1 / s2 (s1, s2 > 0, D > 0): exact as stated.
(3) Pilot benefit B(h) = 2 h (sa - rho sd) - h^2 has quadratic regret
    B(sa - rho sd) - B(h) = ((sa - rho sd) - h)^2 for every h.
Companions: minimum value V(w*) = s1^2 s2^2 (1 - rho^2) / D,
w* < 0 iff rho > s2 / s1, and D >= 0 whenever rho <= 1, s1, s2 > 0.
-/

namespace Collatz.Community.Ledger.HedgingRegretAlgebra

/-- Combined-channel variance at weight `w`. -/
noncomputable def V (s1 s2 rho w : ℝ) : ℝ :=
  w ^ 2 * s1 ^ 2 + (1 - w) ^ 2 * s2 ^ 2 + 2 * w * (1 - w) * rho * s1 * s2

/-- Curvature `D = s1^2 + s2^2 - 2 rho s1 s2`. -/
noncomputable def Dd (s1 s2 rho : ℝ) : ℝ :=
  s1 ^ 2 + s2 ^ 2 - 2 * rho * s1 * s2

/-- Optimal (unconstrained) hedging weight. -/
noncomputable def wstar (s1 s2 rho : ℝ) : ℝ :=
  (s2 ^ 2 - rho * s1 * s2) / Dd s1 s2 rho

/-- Pilot benefit at spend `h`. -/
noncomputable def B (sa sd rho h : ℝ) : ℝ :=
  2 * h * (sa - rho * sd) - h ^ 2

theorem V_expand (s1 s2 rho w : ℝ) :
    V s1 s2 rho w
      = Dd s1 s2 rho * w ^ 2 - 2 * (s2 ^ 2 - rho * s1 * s2) * w + s2 ^ 2 := by
  simp only [V, Dd]; ring

/-- (1) Exact quadratic excess over the optimal weight. -/
theorem V_sub_V_wstar {s1 s2 rho : ℝ} (hD : 0 < Dd s1 s2 rho) (w : ℝ) :
    V s1 s2 rho w - V s1 s2 rho (wstar s1 s2 rho)
      = Dd s1 s2 rho * (w - wstar s1 s2 rho) ^ 2 := by
  rw [V_expand, V_expand]
  simp only [wstar]
  field_simp
  ring

/-- The optimal weight minimises `V` when `D > 0`. -/
theorem V_wstar_le {s1 s2 rho : ℝ} (hD : 0 < Dd s1 s2 rho) (w : ℝ) :
    V s1 s2 rho (wstar s1 s2 rho) ≤ V s1 s2 rho w := by
  have h := V_sub_V_wstar hD w
  have hnn : 0 ≤ Dd s1 s2 rho * (w - wstar s1 s2 rho) ^ 2 :=
    mul_nonneg hD.le (sq_nonneg _)
  linarith

/-- Minimum value in closed form. -/
theorem V_wstar_eq {s1 s2 rho : ℝ} (hD : 0 < Dd s1 s2 rho) :
    V s1 s2 rho (wstar s1 s2 rho)
      = s1 ^ 2 * s2 ^ 2 * (1 - rho ^ 2) / Dd s1 s2 rho := by
  have hDw : Dd s1 s2 rho * wstar s1 s2 rho = s2 ^ 2 - rho * s1 * s2 := by
    simp only [wstar]
    rw [mul_div_cancel₀ _ hD.ne']
  have hDdef : Dd s1 s2 rho = s1 ^ 2 + s2 ^ 2 - 2 * rho * s1 * s2 := rfl
  rw [eq_div_iff hD.ne', V_expand]
  linear_combination
    (Dd s1 s2 rho * wstar s1 s2 rho - (s2 ^ 2 - rho * s1 * s2)) * hDw
      + s2 ^ 2 * hDdef

/-- (2) `w* > 1` iff `rho > s1 / s2`: the stated form is exact. -/
theorem one_lt_wstar_iff {s1 s2 rho : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hD : 0 < Dd s1 s2 rho) :
    1 < wstar s1 s2 rho ↔ s1 / s2 < rho := by
  have key : (1 < wstar s1 s2 rho) ↔ s1 ^ 2 < rho * s1 * s2 := by
    simp only [wstar]
    rw [lt_div_iff₀ hD]
    constructor <;> intro h <;> simp only [Dd] at * <;> linarith
  rw [key]
  constructor
  · intro h
    rw [div_lt_iff₀ hs2]
    by_contra hle
    push_neg at hle
    have h2 := mul_le_mul_of_nonneg_left hle hs1.le
    nlinarith [h, h2]
  · intro h
    rw [div_lt_iff₀ hs2] at h
    have h2 := mul_lt_mul_of_pos_left h hs1
    nlinarith [h2]

/-- Companion: `w* < 0` iff `rho > s2 / s1`. -/
theorem wstar_neg_iff {s1 s2 rho : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hD : 0 < Dd s1 s2 rho) :
    wstar s1 s2 rho < 0 ↔ s2 / s1 < rho := by
  have key : (wstar s1 s2 rho < 0) ↔ s2 ^ 2 < rho * s1 * s2 := by
    simp only [wstar]
    rw [div_neg_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · linarith
      · linarith [hD]
    · intro h
      right
      constructor <;> linarith
  rw [key]
  constructor
  · intro h
    rw [div_lt_iff₀ hs1]
    by_contra hle
    push_neg at hle
    have h2 := mul_le_mul_of_nonneg_left hle hs2.le
    nlinarith [h, h2]
  · intro h
    rw [div_lt_iff₀ hs1] at h
    have h2 := mul_lt_mul_of_pos_left h hs2
    nlinarith [h2]

/-- Curvature is nonnegative for `rho ≤ 1` and positive scales. -/
theorem Dd_nonneg {s1 s2 rho : ℝ}
    (hs1 : 0 < s1) (hs2 : 0 < s2) (hrho : rho ≤ 1) :
    0 ≤ Dd s1 s2 rho := by
  simp only [Dd]
  nlinarith [sq_nonneg (s1 - s2), mul_pos hs1 hs2]

/-- (3) Exact quadratic pilot regret, for every spend `h`
(the hypothesis `sa > rho * sd` is not needed for the identity). -/
theorem B_regret (sa sd rho h : ℝ) :
    B sa sd rho (sa - rho * sd) - B sa sd rho h
      = ((sa - rho * sd) - h) ^ 2 := by
  simp only [B]; ring

/-- Pilot benefit is at most the squared optimal signal. -/
theorem B_le (sa sd rho h : ℝ) :
    B sa sd rho h ≤ (sa - rho * sd) ^ 2 := by
  have h1 := B_regret sa sd rho h
  have h2 : B sa sd rho (sa - rho * sd) = (sa - rho * sd) ^ 2 := by
    simp only [B]; ring
  have hnn := sq_nonneg ((sa - rho * sd) - h)
  linarith

end Collatz.Community.Ledger.HedgingRegretAlgebra
