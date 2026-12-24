import Mathlib

/-!
# Finite-step optimum and rho-interval minimax paired algebra

Abstract finite algebra delegated in lean-caaf80684617 (source notes
n-b6034547bf / n-4bdcbd0438).  For reals `sa sd rho` define
`V sa sd rho = sa^2 + sd^2 - 2 * rho * sa * sd` and the benefit of a
finite step `h` by `B sa sd rho h = 2 * h * (sa - rho * sd) - h^2`.

Results: the exact finite-difference identity, the optimum
`h* = sa - rho * sd` with value `(sa - rho * sd)^2` when positive,
nonpositivity otherwise, and the rho-interval minimax form attained
at the right endpoint `rhi`.

This is abstract algebra only: no census instantiation, no persistence
claim, and no decay statement is proved here.
-/

namespace PairedFiniteStepMinimax

/-- Paired quadratic form. -/
def V (sa sd rho : ℝ) : ℝ := sa ^ 2 + sd ^ 2 - 2 * rho * sa * sd

/-- Benefit of a finite step `h`. -/
def B (sa sd rho h : ℝ) : ℝ := 2 * h * (sa - rho * sd) - h ^ 2

theorem V_sub (sa sd rho h : ℝ) :
    V (sa - h) sd rho - V sa sd rho = h ^ 2 - 2 * h * (sa - rho * sd) := by
  unfold V; ring

theorem B_eq_neg_V_sub (sa sd rho h : ℝ) :
    B sa sd rho h = -(V (sa - h) sd rho - V sa sd rho) := by
  unfold B V; ring

/-- Benefit is a concave quadratic peaked at `sa - rho * sd`. -/
theorem B_eq_peak_sub_sq (sa sd rho h : ℝ) :
    B sa sd rho h = (sa - rho * sd) ^ 2 - (h - (sa - rho * sd)) ^ 2 := by
  unfold B; ring

theorem B_le_peak (sa sd rho h : ℝ) :
    B sa sd rho h ≤ (sa - rho * sd) ^ 2 := by
  rw [B_eq_peak_sub_sq]
  have := sq_nonneg (h - (sa - rho * sd))
  linarith

theorem B_at_peak (sa sd rho : ℝ) :
    B sa sd rho (sa - rho * sd) = (sa - rho * sd) ^ 2 := by
  unfold B; ring

theorem sub_peak (sa sd rho : ℝ) : sa - (sa - rho * sd) = rho * sd := by ring

theorem V_at_peak (sa sd rho : ℝ) :
    V (sa - (sa - rho * sd)) sd rho = sd ^ 2 * (1 - rho ^ 2) := by
  unfold V; ring

theorem B_pos_iff {sa sd rho h : ℝ} (hpos : 0 < h) :
    0 < B sa sd rho h ↔ h < 2 * (sa - rho * sd) := by
  unfold B
  constructor
  · intro hb
    nlinarith [hb, hpos]
  · intro hb
    nlinarith [hb, hpos]

theorem B_nonpos_of_le {sa sd rho h : ℝ} (hge : 0 ≤ h)
    (hle : sa ≤ rho * sd) : B sa sd rho h ≤ 0 := by
  unfold B
  nlinarith [hge, hle, sq_nonneg h]

/-- Worst case over `rho ∈ [rlo, rhi]` is attained at `rhi`
(for `h ≥ 0`, `sd ≥ 0`). -/
theorem B_antitone_rho {sa sd h rho rhi : ℝ} (hge : 0 ≤ h) (hsd : 0 ≤ sd)
    (hrho : rho ≤ rhi) : B sa sd rhi h ≤ B sa sd rho h := by
  unfold B
  nlinarith [mul_nonneg hge hsd, hrho]

theorem B_pos_forall_rho_iff {sa sd h rlo rhi : ℝ}
    (hpos : 0 < h) (hsd : 0 ≤ sd) (hr : rlo ≤ rhi) :
    (∀ rho : ℝ, rlo ≤ rho → rho ≤ rhi → 0 < B sa sd rho h) ↔
      h < 2 * (sa - rhi * sd) := by
  constructor
  · intro hall
    have hb := hall rhi hr le_rfl
    exact (B_pos_iff hpos).mp hb
  · intro hb rho _ hrhi
    have h1 : B sa sd rhi h ≤ B sa sd rho h :=
      B_antitone_rho hpos.le hsd hrhi
    have h2 : 0 < B sa sd rhi h := (B_pos_iff hpos).mpr hb
    linarith

/-- Minimax step and worst-case gain, positive case. -/
theorem minimax_pos {sa sd rlo rhi : ℝ} (hsd : 0 ≤ sd)
    (hpos : 0 < sa - rhi * sd) :
    (∀ rho : ℝ, rlo ≤ rho → rho ≤ rhi →
      B sa sd rho (sa - rhi * sd) ≥ (sa - rhi * sd) ^ 2) ∧
    B sa sd rhi (sa - rhi * sd) = (sa - rhi * sd) ^ 2 := by
  constructor
  · intro rho _ hrhi
    have h1 : B sa sd rhi (sa - rhi * sd) ≤ B sa sd rho (sa - rhi * sd) :=
      B_antitone_rho hpos.le hsd hrhi
    rw [B_at_peak] at h1
    exact h1
  · exact B_at_peak sa sd rhi

/-- Minimax step and worst-case gain, nonpositive case: best step is 0. -/
theorem minimax_nonpos {sa sd rhi : ℝ} (hle : sa ≤ rhi * sd) :
    ∀ h : ℝ, 0 ≤ h → B sa sd rhi h ≤ 0 ∧ B sa sd rhi 0 = 0 := by
  intro h hge
  exact ⟨B_nonpos_of_le hge hle, by unfold B; ring⟩

/-- Unified minimax statement with `max (sa - rhi * sd) 0`. -/
theorem minimax_gain (sa sd rhi : ℝ) :
    B sa sd rhi (max (sa - rhi * sd) 0) = (max (sa - rhi * sd) 0) ^ 2 := by
  by_cases hpos : 0 < sa - rhi * sd
  · rw [max_eq_left hpos.le]
    exact B_at_peak sa sd rhi
  · push Not at hpos
    rw [max_eq_right hpos]
    unfold B; ring

theorem minimax_optimal {sa sd rhi h : ℝ} (hge : 0 ≤ h) :
    B sa sd rhi h ≤ (max (sa - rhi * sd) 0) ^ 2 := by
  by_cases hpos : 0 < sa - rhi * sd
  · rw [max_eq_left hpos.le]
    exact B_le_peak sa sd rhi h
  · push Not at hpos
    rw [max_eq_right hpos]
    have hb : B sa sd rhi h ≤ 0 := B_nonpos_of_le hge (by linarith)
    simpa using hb

end PairedFiniteStepMinimax
