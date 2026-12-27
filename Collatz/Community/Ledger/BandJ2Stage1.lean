import Mathlib

/-! Stage 1 for lean-282e40ac071f (lean-d): j=2 exact band identities.
Definitions are the run50/51 gap formulas at i=2, j=2, X = alpha*t,
hi2 = H2 - 4*t/coeff, for d=1,2,3.  Band-constant table for j/=2 and
D2/ACDE2 redundancy are NOT in this stage.  Abstract exact arithmetic
only: concrete CDEA predicate identification, persistence, gamma and
StepOnS are NOT established. -/
namespace BandJ2Stage1

theorem sign_of_factor_neg {g alpha T f : ℝ}
    (hg : g = (alpha - T) * f) (hf : f < 0) :
    (g < 0 ↔ T < alpha) ∧ (g = 0 ↔ alpha = T) ∧ (0 < g ↔ alpha < T) := by
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩,
    ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hc
    push_neg at hc
    have : 0 ≤ g := by
      rw [hg]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (le_of_lt hf)
    linarith
  · rw [hg]
    exact mul_neg_of_pos_of_neg (by linarith) hf
  · rw [hg] at h
    rcases mul_eq_zero.mp h with h1 | h1
    · linarith
    · linarith
  · rw [hg, h]; simp
  · by_contra hc
    push_neg at hc
    have : g ≤ 0 := by
      rw [hg]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt hf)
    linarith
  · rw [hg]
    exact mul_pos_of_neg_of_neg (by linarith) hf


/-- DEAC i=2 gap at hi2, (j,d)=(2,1): slope alpha*p+3/4, intercept
alpha*3/2+3/2-3*alpha*t, hi2 = 22/13 - (32/13)*t. -/
noncomputable def gapD2_1 (alpha t : ℝ) : ℝ :=
  (alpha * (-3/2) + 3 / 4) * (22/13 - (32/13) * t)
    + alpha * (3 / 2) + 3 / 2 - 3 * alpha * t

/-- EACD i=2 gap at hi2, (j,d)=(2,1). -/
noncomputable def gapE2_1 (alpha t : ℝ) : ℝ :=
  (alpha * (-13/8) + (13/8)) * (22/13 - (32/13) * t)
    + alpha * (5/4) + (5/4) + (-5/2) * alpha * t

theorem pA_eq_neg_coeff_1 : (-13/8 : ℝ) = -(13/8) := by norm_num

theorem gapD2_1_eq (alpha t : ℝ) :
    gapD2_1 alpha t = (alpha - (8/3)) * ((-27/26) + (9/13) * t) := by
  unfold gapD2_1; ring

theorem gapE2_1_eq (alpha t : ℝ) :
    gapE2_1 alpha t = (alpha - (8/3)) * ((-3/2) + (3/2) * t) := by
  unfold gapE2_1; ring

theorem gapD2_1_factor_neg {t : ℝ} (ht : t < 1) :
    (-27/26) + (9/13) * t < 0 := by linarith

theorem gapE2_1_factor_neg {t : ℝ} (ht : t < 1) :
    (-3/2) + (3/2) * t < 0 := by linarith

theorem gapD2_1_sign (alpha : ℝ) {t : ℝ} (ht : t < 1) :
    (gapD2_1 alpha t < 0 ↔ (8/3 : ℝ) < alpha)
      ∧ (gapD2_1 alpha t = 0 ↔ alpha = (8/3))
      ∧ (0 < gapD2_1 alpha t ↔ alpha < (8/3)) :=
  sign_of_factor_neg (gapD2_1_eq alpha t) (gapD2_1_factor_neg ht)

theorem gapE2_1_sign (alpha : ℝ) {t : ℝ} (ht : t < 1) :
    (gapE2_1 alpha t < 0 ↔ (8/3 : ℝ) < alpha)
      ∧ (gapE2_1 alpha t = 0 ↔ alpha = (8/3))
      ∧ (0 < gapE2_1 alpha t ↔ alpha < (8/3)) :=
  sign_of_factor_neg (gapE2_1_eq alpha t) (gapE2_1_factor_neg ht)


/-- DEAC i=2 gap at hi2, (j,d)=(2,2): slope alpha*p+3/4, intercept
alpha*3/2+3/2-3*alpha*t, hi2 = 50/47 - (64/47)*t. -/
noncomputable def gapD2_2 (alpha t : ℝ) : ℝ :=
  (alpha * (-21/8) + 3 / 4) * (50/47 - (64/47) * t)
    + alpha * (3 / 2) + 3 / 2 - 3 * alpha * t

/-- EACD i=2 gap at hi2, (j,d)=(2,2). -/
noncomputable def gapE2_2 (alpha t : ℝ) : ℝ :=
  (alpha * (-47/16) + (47/16)) * (50/47 - (64/47) * t)
    + alpha * (7/8) + (7/8) + (-7/4) * alpha * t

theorem pA_eq_neg_coeff_2 : (-47/16 : ℝ) = -(47/16) := by norm_num

theorem gapD2_2_eq (alpha t : ℝ) :
    gapD2_2 alpha t = (alpha - (16/9)) * ((-243/188) + (27/47) * t) := by
  unfold gapD2_2; ring

theorem gapE2_2_eq (alpha t : ℝ) :
    gapE2_2 alpha t = (alpha - (16/9)) * ((-9/4) + (9/4) * t) := by
  unfold gapE2_2; ring

theorem gapD2_2_factor_neg {t : ℝ} (ht : t < 1) :
    (-243/188) + (27/47) * t < 0 := by linarith

theorem gapE2_2_factor_neg {t : ℝ} (ht : t < 1) :
    (-9/4) + (9/4) * t < 0 := by linarith

theorem gapD2_2_sign (alpha : ℝ) {t : ℝ} (ht : t < 1) :
    (gapD2_2 alpha t < 0 ↔ (16/9 : ℝ) < alpha)
      ∧ (gapD2_2 alpha t = 0 ↔ alpha = (16/9))
      ∧ (0 < gapD2_2 alpha t ↔ alpha < (16/9)) :=
  sign_of_factor_neg (gapD2_2_eq alpha t) (gapD2_2_factor_neg ht)

theorem gapE2_2_sign (alpha : ℝ) {t : ℝ} (ht : t < 1) :
    (gapE2_2 alpha t < 0 ↔ (16/9 : ℝ) < alpha)
      ∧ (gapE2_2 alpha t = 0 ↔ alpha = (16/9))
      ∧ (0 < gapE2_2 alpha t ↔ alpha < (16/9)) :=
  sign_of_factor_neg (gapE2_2_eq alpha t) (gapE2_2_factor_neg ht)


/-- DEAC i=2 gap at hi2, (j,d)=(2,3): slope alpha*p+3/4, intercept
alpha*3/2+3/2-3*alpha*t, hi2 = 118/157 - (128/157)*t. -/
noncomputable def gapD2_3 (alpha t : ℝ) : ℝ :=
  (alpha * (-69/16) + 3 / 4) * (118/157 - (128/157) * t)
    + alpha * (3 / 2) + 3 / 2 - 3 * alpha * t

/-- EACD i=2 gap at hi2, (j,d)=(2,3). -/
noncomputable def gapE2_3 (alpha t : ℝ) : ℝ :=
  (alpha * (-157/32) + (157/32)) * (118/157 - (128/157) * t)
    + alpha * (5/16) + (5/16) + (-5/8) * alpha * t

theorem pA_eq_neg_coeff_3 : (-157/32 : ℝ) = -(157/32) := by norm_num

theorem gapD2_3_eq (alpha t : ℝ) :
    gapD2_3 alpha t = (alpha - (32/27)) * ((-2187/1256) + (81/157) * t) := by
  unfold gapD2_3; ring

theorem gapE2_3_eq (alpha t : ℝ) :
    gapE2_3 alpha t = (alpha - (32/27)) * ((-27/8) + (27/8) * t) := by
  unfold gapE2_3; ring

theorem gapD2_3_factor_neg {t : ℝ} (ht : t < 1) :
    (-2187/1256) + (81/157) * t < 0 := by linarith

theorem gapE2_3_factor_neg {t : ℝ} (ht : t < 1) :
    (-27/8) + (27/8) * t < 0 := by linarith

theorem gapD2_3_sign (alpha : ℝ) {t : ℝ} (ht : t < 1) :
    (gapD2_3 alpha t < 0 ↔ (32/27 : ℝ) < alpha)
      ∧ (gapD2_3 alpha t = 0 ↔ alpha = (32/27))
      ∧ (0 < gapD2_3 alpha t ↔ alpha < (32/27)) :=
  sign_of_factor_neg (gapD2_3_eq alpha t) (gapD2_3_factor_neg ht)

theorem gapE2_3_sign (alpha : ℝ) {t : ℝ} (ht : t < 1) :
    (gapE2_3 alpha t < 0 ↔ (32/27 : ℝ) < alpha)
      ∧ (gapE2_3 alpha t = 0 ↔ alpha = (32/27))
      ∧ (0 < gapE2_3 alpha t ↔ alpha < (32/27)) :=
  sign_of_factor_neg (gapE2_3_eq alpha t) (gapE2_3_factor_neg ht)


end BandJ2Stage1
