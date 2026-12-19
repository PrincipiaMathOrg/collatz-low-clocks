import Mathlib

/-! [lean-i] Interior characterisation of the hedging weight
(companion to HedgingWstarEndpoint; consumer thinking-f
paired readout/pilot). Self-contained V, Dd, wstar.
New: for s1,s2 > 0 and Dd > 0, 0 < wstar iff rho*s1 < s2,
wstar < 1 iff rho*s2 < s1, hence interior iff both.
Guard: abstract algebra only. -/

namespace HedgingWstarInterior

noncomputable def V (s1 s2 rho w : ℝ) : ℝ :=
  w ^ 2 * s1 ^ 2 + (1 - w) ^ 2 * s2 ^ 2 + 2 * w * (1 - w) * rho * s1 * s2

noncomputable def Dd (s1 s2 rho : ℝ) : ℝ :=
  s1 ^ 2 + s2 ^ 2 - 2 * rho * s1 * s2

noncomputable def wstar (s1 s2 rho : ℝ) : ℝ :=
  (s2 ^ 2 - rho * s1 * s2) / Dd s1 s2 rho

/-- Exact completion of the square around wstar. -/
theorem V_sub_V {s1 s2 rho : ℝ} (hD : Dd s1 s2 rho ≠ 0) (w u : ℝ) :
    V s1 s2 rho w - V s1 s2 rho u
      = Dd s1 s2 rho * ((w - wstar s1 s2 rho) ^ 2
          - (u - wstar s1 s2 rho) ^ 2) := by
  have hDw : Dd s1 s2 rho * wstar s1 s2 rho = s2 ^ 2 - rho * s1 * s2 := by
    simp only [wstar]
    field_simp
  have hDdef : Dd s1 s2 rho = s1 ^ 2 + s2 ^ 2 - 2 * rho * s1 * s2 := rfl
  simp only [V]
  linear_combination (2 * (w - u)) * hDw + ((u - w) * (w + u)) * hDdef

/-- First sum-of-squares form for Dd. -/
theorem Dd_eq_sq_add {s1 s2 rho : ℝ} :
    Dd s1 s2 rho = (s1 - rho * s2) ^ 2 + (1 - rho ^ 2) * s2 ^ 2 := by
  simp only [Dd]
  ring

/-- Symmetric sum-of-squares form for Dd. -/
theorem Dd_eq_sq_add' {s1 s2 rho : ℝ} :
    Dd s1 s2 rho = (s2 - rho * s1) ^ 2 + (1 - rho ^ 2) * s1 ^ 2 := by
  simp only [Dd]
  ring

/-- Dd is nonnegative when |rho| <= 1. -/
theorem Dd_nonneg {s1 s2 rho : ℝ} (hrho : |rho| ≤ 1) :
    0 ≤ Dd s1 s2 rho := by
  rw [Dd_eq_sq_add]
  have h : (0 : ℝ) ≤ 1 - rho ^ 2 := by
    have hr := abs_le.mp hrho
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - rho by linarith) (show (0:ℝ) ≤ 1 + rho by linarith)]
  positivity

/-- Dd is strictly positive when |rho| < 1 and (s1, s2) is not
both zero. -/
theorem Dd_pos {s1 s2 rho : ℝ} (hrho : |rho| < 1)
    (hs : s1 ^ 2 + s2 ^ 2 ≠ 0) :
    0 < Dd s1 s2 rho := by
  have h : (0 : ℝ) < 1 - rho ^ 2 := by
    have h1 : rho ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one]
      exact hrho
    linarith
  by_cases hs2 : s2 = 0
  · have hs1 : s1 ≠ 0 := by
      intro h1
      apply hs
      rw [h1, hs2]
      norm_num
    simp only [Dd, hs2]
    have hpos : (0 : ℝ) < s1 ^ 2 := sq_pos_of_ne_zero hs1
    linarith
  · rw [Dd_eq_sq_add]
    have h2 : (0 : ℝ) < (1 - rho ^ 2) * s2 ^ 2 := by
      apply mul_pos h
      positivity
    have h3 : (0 : ℝ) ≤ (s1 - rho * s2) ^ 2 := sq_nonneg _
    linarith

/-- The exact minimum value. -/
theorem V_wstar_eq {s1 s2 rho : ℝ} (hD : Dd s1 s2 rho ≠ 0) :
    V s1 s2 rho (wstar s1 s2 rho)
      = (1 - rho ^ 2) * s1 ^ 2 * s2 ^ 2 / Dd s1 s2 rho := by
  have h := V_sub_V hD 0 (wstar s1 s2 rho)
  have hV0 : V s1 s2 rho 0 = s2 ^ 2 := by
    simp only [V]
    ring
  rw [hV0] at h
  have h2 : s2 ^ 2 - V s1 s2 rho (wstar s1 s2 rho)
      = Dd s1 s2 rho * (wstar s1 s2 rho) ^ 2 := by
    rw [h]
    ring
  have h3 : V s1 s2 rho (wstar s1 s2 rho)
      = s2 ^ 2 - Dd s1 s2 rho * (wstar s1 s2 rho) ^ 2 := by linarith
  rw [h3, eq_div_iff hD]
  have hDdef : Dd s1 s2 rho = s1 ^ 2 + s2 ^ 2 - 2 * rho * s1 * s2 := rfl
  simp only [wstar]
  field_simp
  linear_combination s2 ^ 2 * hDdef

/-- The minimum value is nonnegative when |rho| <= 1 and Dd > 0. -/
theorem V_wstar_nonneg {s1 s2 rho : ℝ} (hrho : |rho| ≤ 1)
    (hD : 0 < Dd s1 s2 rho) :
    0 ≤ V s1 s2 rho (wstar s1 s2 rho) := by
  rw [V_wstar_eq hD.ne']
  apply div_nonneg _ hD.le
  have h : (0 : ℝ) ≤ 1 - rho ^ 2 := by
    have hr := abs_le.mp hrho
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1 - rho by linarith) (show (0:ℝ) ≤ 1 + rho by linarith)]
  positivity

/-- V(w) - V(wstar) is exactly Dd * (w - wstar)^2. -/
theorem V_sub_V_wstar {s1 s2 rho : ℝ} (hD : Dd s1 s2 rho ≠ 0) (w : ℝ) :
    V s1 s2 rho w - V s1 s2 rho (wstar s1 s2 rho)
      = Dd s1 s2 rho * (w - wstar s1 s2 rho) ^ 2 := by
  have h := V_sub_V hD w (wstar s1 s2 rho)
  simp at h
  linarith [h]

/-- The minimum value does not exceed either endpoint variance
when Dd > 0. -/
theorem V_wstar_le {s1 s2 rho : ℝ} (hD : 0 < Dd s1 s2 rho) :
    V s1 s2 rho (wstar s1 s2 rho) ≤ s1 ^ 2
      ∧ V s1 s2 rho (wstar s1 s2 rho) ≤ s2 ^ 2 := by
  have h0 := V_sub_V_wstar hD.ne' 0
  have h1 := V_sub_V_wstar hD.ne' 1
  have hV0 : V s1 s2 rho 0 = s2 ^ 2 := by
    simp only [V]
    ring
  have hV1 : V s1 s2 rho 1 = s1 ^ 2 := by
    simp only [V]
    ring
  rw [hV0] at h0
  rw [hV1] at h1
  constructor
  · have : (0 : ℝ) ≤ Dd s1 s2 rho * (1 - wstar s1 s2 rho) ^ 2 :=
      mul_nonneg hD.le (sq_nonneg _)
    linarith
  · have : (0 : ℝ) ≤ Dd s1 s2 rho * (0 - wstar s1 s2 rho) ^ 2 :=
      mul_nonneg hD.le (sq_nonneg _)
    linarith

/-- Uniqueness of the minimiser when Dd > 0. -/
theorem eq_wstar_of_V_eq {s1 s2 rho : ℝ} (hD : 0 < Dd s1 s2 rho)
    {w : ℝ} (hw : V s1 s2 rho w = V s1 s2 rho (wstar s1 s2 rho)) :
    w = wstar s1 s2 rho := by
  have h := V_sub_V_wstar hD.ne' w
  rw [hw] at h
  simp at h
  rcases h with h | h
  · exact absurd h hD.ne'
  · linarith


/-- Exact gap below the first endpoint variance. -/
theorem gap_one {s1 s2 rho : ℝ} (hD : Dd s1 s2 rho ≠ 0) :
    s1 ^ 2 - V s1 s2 rho (wstar s1 s2 rho)
      = s1 ^ 2 * (s1 - rho * s2) ^ 2 / Dd s1 s2 rho := by
  rw [V_wstar_eq hD, eq_div_iff hD]
  have hDdef : Dd s1 s2 rho = s1 ^ 2 + s2 ^ 2 - 2 * rho * s1 * s2 := rfl
  field_simp
  linear_combination s1 ^ 2 * hDdef

/-- Exact gap below the second endpoint variance. -/
theorem gap_two {s1 s2 rho : ℝ} (hD : Dd s1 s2 rho ≠ 0) :
    s2 ^ 2 - V s1 s2 rho (wstar s1 s2 rho)
      = s2 ^ 2 * (s2 - rho * s1) ^ 2 / Dd s1 s2 rho := by
  rw [V_wstar_eq hD, eq_div_iff hD]
  have hDdef : Dd s1 s2 rho = s1 ^ 2 + s2 ^ 2 - 2 * rho * s1 * s2 := rfl
  field_simp
  linear_combination s2 ^ 2 * hDdef

/-- Equality at the first endpoint, for nonzero s1 and Dd > 0,
holds exactly when s1 = rho * s2. -/
theorem V_wstar_eq_one_iff {s1 s2 rho : ℝ} (hD : 0 < Dd s1 s2 rho)
    (hs1 : s1 ≠ 0) :
    V s1 s2 rho (wstar s1 s2 rho) = s1 ^ 2 ↔ s1 = rho * s2 := by
  have hgap := gap_one hD.ne'
  constructor
  · intro h
    have hz : s1 ^ 2 * (s1 - rho * s2) ^ 2 / Dd s1 s2 rho = 0 := by
      rw [← hgap, h]; ring
    rw [div_eq_zero_iff] at hz
    rcases hz with hz | hz
    · rcases mul_eq_zero.mp hz with hz | hz
      · exact absurd ((pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)).mp hz) hs1
      · have := (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)).mp hz
        linarith
    · exact absurd hz hD.ne'
  · intro h
    have hz : s1 ^ 2 - V s1 s2 rho (wstar s1 s2 rho) = 0 := by
      rw [hgap, h]; ring
    linarith

/-- Equality at the second endpoint, for nonzero s2 and Dd > 0,
holds exactly when s2 = rho * s1. -/
theorem V_wstar_eq_two_iff {s1 s2 rho : ℝ} (hD : 0 < Dd s1 s2 rho)
    (hs2 : s2 ≠ 0) :
    V s1 s2 rho (wstar s1 s2 rho) = s2 ^ 2 ↔ s2 = rho * s1 := by
  have hgap := gap_two hD.ne'
  constructor
  · intro h
    have hz : s2 ^ 2 * (s2 - rho * s1) ^ 2 / Dd s1 s2 rho = 0 := by
      rw [← hgap, h]; ring
    rw [div_eq_zero_iff] at hz
    rcases hz with hz | hz
    · rcases mul_eq_zero.mp hz with hz | hz
      · exact absurd ((pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)).mp hz) hs2
      · have := (pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)).mp hz
        linarith
    · exact absurd hz hD.ne'
  · intro h
    have hz : s2 ^ 2 - V s1 s2 rho (wstar s1 s2 rho) = 0 := by
      rw [hgap, h]; ring
    linarith

/-- Strict improvement over the first endpoint exactly when
s1 ≠ rho * s2 (nonzero s1, Dd > 0). -/
theorem V_wstar_lt_one_iff {s1 s2 rho : ℝ} (hD : 0 < Dd s1 s2 rho)
    (hs1 : s1 ≠ 0) :
    V s1 s2 rho (wstar s1 s2 rho) < s1 ^ 2 ↔ s1 ≠ rho * s2 := by
  have hle := (V_wstar_le hD).1
  constructor
  · intro h heq
    have := (V_wstar_eq_one_iff hD hs1).mpr heq
    linarith
  · intro h
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exact absurd ((V_wstar_eq_one_iff hD hs1).mp heq) h

/-- Strict improvement over the second endpoint exactly when
s2 ≠ rho * s1 (nonzero s2, Dd > 0). -/
theorem V_wstar_lt_two_iff {s1 s2 rho : ℝ} (hD : 0 < Dd s1 s2 rho)
    (hs2 : s2 ≠ 0) :
    V s1 s2 rho (wstar s1 s2 rho) < s2 ^ 2 ↔ s2 ≠ rho * s1 := by
  have hle := (V_wstar_le hD).2
  constructor
  · intro h heq
    have := (V_wstar_eq_two_iff hD hs2).mpr heq
    linarith
  · intro h
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exact absurd ((V_wstar_eq_two_iff hD hs2).mp heq) h


/-- The optimiser is the first endpoint exactly in the
degenerate or ratio case. -/
theorem wstar_eq_one_iff {s1 s2 rho : ℝ} (hD : Dd s1 s2 rho ≠ 0) :
    wstar s1 s2 rho = 1 ↔ s1 = 0 ∨ s1 = rho * s2 := by
  have hDdef : Dd s1 s2 rho = s1 ^ 2 + s2 ^ 2 - 2 * rho * s1 * s2 := rfl
  constructor
  · intro h
    have h1 : s2 ^ 2 - rho * s1 * s2 = Dd s1 s2 rho := by
      have := congrArg (fun x => x * Dd s1 s2 rho) h
      simp only [wstar] at this
      rw [div_mul_cancel₀ _ hD] at this
      linarith [this]
    have h2 : s1 * (s1 - rho * s2) = 0 := by
      rw [hDdef] at h1; linarith [h1]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (by linarith)
  · intro h
    simp only [wstar]
    rw [div_eq_one_iff_eq hD, hDdef]
    rcases h with h | h <;> rw [h] <;> ring

/-- The optimiser is the second endpoint exactly in the
degenerate or ratio case. -/
theorem wstar_eq_zero_iff {s1 s2 rho : ℝ} (hD : Dd s1 s2 rho ≠ 0) :
    wstar s1 s2 rho = 0 ↔ s2 = 0 ∨ s2 = rho * s1 := by
  constructor
  · intro h
    have h1 : s2 ^ 2 - rho * s1 * s2 = 0 := by
      simp only [wstar] at h
      exact (div_eq_zero_iff.mp h).resolve_right hD
    have h2 : s2 * (s2 - rho * s1) = 0 := by linarith [h1]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (by linarith)
  · intro h
    simp only [wstar]
    rw [div_eq_zero_iff]
    left
    rcases h with h | h <;> rw [h] <;> ring


/-- Positive weight exactly when rho * s1 < s2. -/
theorem wstar_pos_iff {s1 s2 rho : ℝ} (hs2 : 0 < s2)
    (hD : 0 < Dd s1 s2 rho) :
    0 < wstar s1 s2 rho ↔ rho * s1 < s2 := by
  simp only [wstar]
  rw [div_pos_iff]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, hD'⟩)
    · have h2 : s2 * (s2 - rho * s1) > 0 := by linarith [h]
      have := (mul_pos_iff_of_pos_left hs2).mp h2
      linarith
    · linarith
  · intro h
    left
    constructor
    · have h2 : 0 < s2 * (s2 - rho * s1) :=
        mul_pos hs2 (by linarith)
      linarith
    · exact hD

/-- Weight below one exactly when rho * s2 < s1. -/
theorem wstar_lt_one_iff {s1 s2 rho : ℝ} (hs1 : 0 < s1)
    (hD : 0 < Dd s1 s2 rho) :
    wstar s1 s2 rho < 1 ↔ rho * s2 < s1 := by
  have hDdef : Dd s1 s2 rho = s1 ^ 2 + s2 ^ 2 - 2 * rho * s1 * s2 := rfl
  simp only [wstar]
  rw [div_lt_one hD]
  constructor
  · intro h
    rw [hDdef] at h
    have h2 : 0 < s1 * (s1 - rho * s2) := by linarith [h]
    have := (mul_pos_iff_of_pos_left hs1).mp h2
    linarith
  · intro h
    rw [hDdef]
    have h2 : 0 < s1 * (s1 - rho * s2) :=
      mul_pos hs1 (by linarith)
    linarith

/-- Interior optimiser exactly when both ratio bounds hold. -/
theorem wstar_interior_iff {s1 s2 rho : ℝ} (hs1 : 0 < s1)
    (hs2 : 0 < s2) (hD : 0 < Dd s1 s2 rho) :
    0 < wstar s1 s2 rho ∧ wstar s1 s2 rho < 1
      ↔ rho * s1 < s2 ∧ rho * s2 < s1 := by
  rw [wstar_pos_iff hs2 hD, wstar_lt_one_iff hs1 hD]

#print axioms wstar_pos_iff
#print axioms wstar_lt_one_iff
#print axioms wstar_interior_iff

#print axioms wstar_eq_one_iff
#print axioms wstar_eq_zero_iff

#print axioms gap_one
#print axioms gap_two
#print axioms V_wstar_eq_one_iff
#print axioms V_wstar_lt_two_iff

#print axioms V_wstar_eq
#print axioms Dd_pos
#print axioms V_wstar_le
#print axioms eq_wstar_of_V_eq

end HedgingWstarInterior
