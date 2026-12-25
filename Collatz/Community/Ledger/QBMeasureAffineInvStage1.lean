import Mathlib

/- [lean-e] Q(B) limit-measure M(theta), stage 1: abstract A + B/theta
endpoint algebra. Critical-theta sorting ingredient for lean-ace7563a2b8a:
two such endpoints cross at most once on theta > 0, their ordering is
decided by the affine numerator (A1-A2)*theta + (B1-B2), and that ordering
is constant on any interval whose endpoints both give it the same strict
sign. The 6-piece M(theta) formula, the tuple enumeration/pruning, and
the identification of M with the limit-window union are NOT established
here. Collatz not proved. -/

namespace CollatzConjecture.QBMeasureAffineInv

/-- Endpoint of the form occurring in the M(theta) pieces. -/
noncomputable def affineInv (A B t : ℝ) : ℝ := A + B / t

theorem affineInv_sub (A1 B1 A2 B2 t : ℝ) :
    affineInv A1 B1 t - affineInv A2 B2 t
      = (A1 - A2) + (B1 - B2) / t := by
  unfold affineInv
  rw [sub_div]
  ring

theorem mul_affineInv_sub {t : ℝ} (ht : t ≠ 0) (A1 B1 A2 B2 : ℝ) :
    t * (affineInv A1 B1 t - affineInv A2 B2 t)
      = (A1 - A2) * t + (B1 - B2) := by
  rw [affineInv_sub]
  field_simp

/-- Ordering of two endpoints is decided by the affine numerator. -/
theorem affineInv_lt_iff {t : ℝ} (ht : 0 < t) (A1 B1 A2 B2 : ℝ) :
    affineInv A1 B1 t < affineInv A2 B2 t
      ↔ (A1 - A2) * t + (B1 - B2) < 0 := by
  have h := mul_affineInv_sub (ne_of_gt ht) A1 B1 A2 B2
  constructor
  · intro hlt
    have : t * (affineInv A1 B1 t - affineInv A2 B2 t) < 0 :=
      mul_neg_of_pos_of_neg ht (sub_neg.mpr hlt)
    rw [h] at this
    exact this
  · intro hneg
    have : t * (affineInv A1 B1 t - affineInv A2 B2 t) < 0 := by
      rw [h]; exact hneg
    have hsub : affineInv A1 B1 t - affineInv A2 B2 t < 0 :=
      neg_of_mul_neg_right this (le_of_lt ht)
    exact sub_neg.mp hsub

theorem affineInv_eq_iff {t : ℝ} (ht : 0 < t) (A1 B1 A2 B2 : ℝ) :
    affineInv A1 B1 t = affineInv A2 B2 t
      ↔ (A1 - A2) * t + (B1 - B2) = 0 := by
  have h := mul_affineInv_sub (ne_of_gt ht) A1 B1 A2 B2
  constructor
  · intro heq
    have : t * (affineInv A1 B1 t - affineInv A2 B2 t) = 0 := by
      rw [heq, sub_self, mul_zero]
    rw [h] at this
    exact this
  · intro hzero
    have : t * (affineInv A1 B1 t - affineInv A2 B2 t) = 0 := by
      rw [h]; exact hzero
    rcases mul_eq_zero.mp this with ht0 | hsub
    · exact absurd ht0 (ne_of_gt ht)
    · exact sub_eq_zero.mp hsub

/-- Two endpoints cross at most once on theta > 0: equality at two
distinct positive thetas forces the coefficients to agree, hence the
endpoints agree at every theta. -/
theorem affineInv_eq_of_eq_eq {t1 t2 : ℝ} (ht1 : 0 < t1) (ht2 : 0 < t2)
    (hne : t1 ≠ t2) {A1 B1 A2 B2 : ℝ}
    (h1 : affineInv A1 B1 t1 = affineInv A2 B2 t1)
    (h2 : affineInv A1 B1 t2 = affineInv A2 B2 t2) :
    A1 = A2 ∧ B1 = B2 := by
  have g1 := (affineInv_eq_iff ht1 A1 B1 A2 B2).mp h1
  have g2 := (affineInv_eq_iff ht2 A1 B1 A2 B2).mp h2
  have hA : A1 - A2 = 0 := by
    by_contra hneA
    have htsub : (A1 - A2) * (t1 - t2) = 0 := by linarith
    rcases mul_eq_zero.mp htsub with h | h
    · exact hneA h
    · exact hne (sub_eq_zero.mp h)
  have hB : B1 - B2 = 0 := by
    rw [hA] at g1
    simpa using g1
  exact ⟨sub_eq_zero.mp hA, sub_eq_zero.mp hB⟩

theorem affineInv_eq_all_of_eq_eq {t1 t2 : ℝ} (ht1 : 0 < t1)
    (ht2 : 0 < t2) (hne : t1 ≠ t2) {A1 B1 A2 B2 : ℝ}
    (h1 : affineInv A1 B1 t1 = affineInv A2 B2 t1)
    (h2 : affineInv A1 B1 t2 = affineInv A2 B2 t2) (t : ℝ) :
    affineInv A1 B1 t = affineInv A2 B2 t := by
  obtain ⟨hA, hB⟩ := affineInv_eq_of_eq_eq ht1 ht2 hne h1 h2
  rw [hA, hB]

/-- An affine numerator negative at both ends of an interval is negative
throughout: no critical theta (ordering change) lies strictly inside an
interval on which the numerator keeps one strict sign at the ends. -/
theorem affine_neg_of_neg_of_neg {c d t1 t t2 : ℝ}
    (h1 : t1 ≤ t) (h2 : t ≤ t2)
    (hg1 : c * t1 + d < 0) (hg2 : c * t2 + d < 0) :
    c * t + d < 0 := by
  rcases eq_or_lt_of_le (le_trans h1 h2) with heq | hlt
  · have ht : t = t1 := le_antisymm (heq ▸ h2) h1
    rw [ht]; exact hg1
  · have key : (t2 - t) * (c * t1 + d) + (t - t1) * (c * t2 + d)
        = (t2 - t1) * (c * t + d) := by ring
    have hsum : (t2 - t) * (c * t1 + d) + (t - t1) * (c * t2 + d) < 0 := by
      rcases eq_or_lt_of_le h1 with ht1 | ht1
      · have : t = t1 := ht1.symm
        rw [this]
        have hterm := mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hg1
        simp only [sub_self, zero_mul, add_zero]
        exact hterm
      · rcases eq_or_lt_of_le h2 with ht2 | ht2
        · have : t = t2 := ht2
          rw [this]
          have hterm := mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hg2
          simp only [sub_self, zero_mul, zero_add]
          exact hterm
        · exact add_neg
            (mul_neg_of_pos_of_neg (sub_pos.mpr ht2) hg1)
            (mul_neg_of_pos_of_neg (sub_pos.mpr ht1) hg2)
    rw [key] at hsum
    exact neg_of_mul_neg_right hsum (le_of_lt (sub_pos.mpr hlt))

/-- Ordering constancy between critical thetas, endpoint form. -/
theorem affineInv_lt_of_lt_of_lt {t1 t t2 : ℝ} (ht : 0 < t)
    (h1 : t1 ≤ t) (h2 : t ≤ t2) {A1 B1 A2 B2 : ℝ}
    (hg1 : (A1 - A2) * t1 + (B1 - B2) < 0)
    (hg2 : (A1 - A2) * t2 + (B1 - B2) < 0) :
    affineInv A1 B1 t < affineInv A2 B2 t :=
  (affineInv_lt_iff ht A1 B1 A2 B2).mpr
    (affine_neg_of_neg_of_neg h1 h2 hg1 hg2)

/-- Monotonicity in theta, sign of B deciding the direction. -/
theorem affineInv_antitone_of_nonneg {B : ℝ} (hB : 0 ≤ B) (A : ℝ)
    {t1 t2 : ℝ} (ht1 : 0 < t1) (h12 : t1 ≤ t2) :
    affineInv A B t2 ≤ affineInv A B t1 := by
  unfold affineInv
  have ht2 : 0 < t2 := lt_of_lt_of_le ht1 h12
  have hdiv : B / t2 ≤ B / t1 :=
    div_le_div_of_nonneg_left hB ht1 h12
  linarith

theorem affineInv_monotone_of_nonpos {B : ℝ} (hB : B ≤ 0) (A : ℝ)
    {t1 t2 : ℝ} (ht1 : 0 < t1) (h12 : t1 ≤ t2) :
    affineInv A B t1 ≤ affineInv A B t2 := by
  have h := affineInv_antitone_of_nonneg (neg_nonneg.mpr hB) A ht1 h12
  unfold affineInv at h ⊢
  rw [neg_div, neg_div] at h
  linarith

/-- Root of an endpoint: A + B/t = 0 at t = -B/A when that is positive. -/
theorem affineInv_root {A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) :
    affineInv A B (-B / A) = 0 := by
  unfold affineInv
  field_simp
  ring

/-- The five joins of the stated 6-piece formula, in order inside
[1, 3/2). Arithmetic only; that M(theta) has these joins is not proved
here. -/
theorem qb_joins_ordered :
    (1 : ℝ) < 256 / 243 ∧ (256 : ℝ) / 243 < 2432 / 2187
      ∧ (2432 : ℝ) / 2187 < 66560 / 59049
      ∧ (66560 : ℝ) / 59049 < 32 / 27
      ∧ (32 : ℝ) / 27 < 74240 / 59049
      ∧ (74240 : ℝ) / 59049 < 3 / 2 := by
  norm_num

/-- Stated extreme values are ordered and lie in (0, 1/4): arithmetic
only, not a proof that M attains them. -/
theorem qb_extremes_ordered :
    (0 : ℝ) < 245 / 1296 ∧ (245 : ℝ) / 1296 < 7229 / 34992
      ∧ (7229 : ℝ) / 34992 < 1 / 4 := by
  norm_num

end CollatzConjecture.QBMeasureAffineInv
