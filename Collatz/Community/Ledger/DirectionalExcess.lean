import Mathlib

/- [lean-f] Prep for lean-43776aabba0b directional excess.
   Separate file/statements from lean-i 4eef mixture/TV-slope.
   D = max(0, E wp - max_b E w_b) <= dist_TV(wp,u) * range(h)
   for every convex combination u of the bases (hence for the
   minimizing u). Midpoint-shift proof. -/

namespace CollatzConjecture.DirectionalExcess

open Finset

/-- Expectation of `h` under weights `v`. -/
def E {n : ℕ} (v h : Fin n → ℝ) : ℝ := ∑ i, v i * h i

theorem directional_excess_le {n K : ℕ} (hn : 0 < n) (hK : 0 < K)
    (h : Fin n → ℝ) (w : Fin K → Fin n → ℝ) (wp : Fin n → ℝ)
    (hw : ∀ b i, 0 ≤ w b i) (hw1 : ∀ b, ∑ i, w b i = 1)
    (hwp : ∀ i, 0 ≤ wp i) (hwp1 : ∑ i, wp i = 1)
    (c : Fin K → ℝ) (hc : ∀ b, 0 ≤ c b) (hc1 : ∑ b, c b = 1) :
    ∃ b0, (∀ b, E (w b) h ≤ E (w b0) h) ∧
      max 0 (E wp h - E (w b0) h)
        ≤ ((1 / 2) * ∑ i, |wp i - ∑ b, c b * w b i|)
          * ((Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ h)
            - (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ h)) := by
  obtain ⟨b0, -, hb0⟩ :=
    Finset.exists_max_image Finset.univ (fun b => E (w b) h)
      ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  refine ⟨b0, fun b => hb0 b (Finset.mem_univ b), ?_⟩
  set u : Fin n → ℝ := fun i => ∑ b, c b * w b i with hu
  set Hmax := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ h with hHmax
  set Hmin := Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ h with hHmin
  have hle_max : ∀ i, h i ≤ Hmax :=
    fun i => Finset.le_sup' h (Finset.mem_univ i)
  have hmin_le : ∀ i, Hmin ≤ h i :=
    fun i => Finset.inf'_le h (Finset.mem_univ i)
  have hrange : 0 ≤ Hmax - Hmin := by
    have := hle_max ⟨0, hn⟩
    have := hmin_le ⟨0, hn⟩
    linarith
  -- Combo expectation is a convex combination of base expectations.
  have hEu : E u h = ∑ b, c b * E (w b) h := by
    simp only [E, hu, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hEu_le : E u h ≤ E (w b0) h := by
    rw [hEu]
    calc ∑ b, c b * E (w b) h ≤ ∑ b, c b * E (w b0) h :=
          Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (hb0 b (Finset.mem_univ b)) (hc b)
      _ = E (w b0) h := by rw [← Finset.sum_mul, hc1, one_mul]
  have hu1 : ∑ i, u i = 1 := by
    simp only [hu]
    rw [Finset.sum_comm]
    have : ∀ b, ∑ i, c b * w b i = c b := by
      intro b
      rw [← Finset.mul_sum, hw1 b, mul_one]
    rw [Finset.sum_congr rfl fun b _ => this b]
    exact hc1
  -- Midpoint shift: E wp - E u = sum_i (wp_i-u_i)(h_i-mid).
  set mid : ℝ := (Hmax + Hmin) / 2 with hmid
  have hdiff : E wp h - E u h
      = ∑ i, (wp i - u i) * (h i - mid) := by
    unfold E
    rw [← Finset.sum_sub_distrib]
    have hzero : ∑ i, (wp i - u i) * mid = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hwp1, hu1]
      norm_num
    have : ∑ i, (wp i * h i - u i * h i)
        = ∑ i, ((wp i - u i) * (h i - mid) + (wp i - u i) * mid) := by
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, Finset.sum_add_distrib, hzero, add_zero]
  have hbound : E wp h - E u h
      ≤ ((1 / 2) * ∑ i, |wp i - u i|) * (Hmax - Hmin) := by
    rw [hdiff]
    have hterm : ∀ i, (wp i - u i) * (h i - mid)
        ≤ |wp i - u i| * ((Hmax - Hmin) / 2) := by
      intro i
      have habs : |h i - mid| ≤ (Hmax - Hmin) / 2 := by
        rw [abs_le]
        constructor <;> linarith [hle_max i, hmin_le i]
      calc (wp i - u i) * (h i - mid)
          ≤ |(wp i - u i) * (h i - mid)| := le_abs_self _
        _ = |wp i - u i| * |h i - mid| := abs_mul _ _
        _ ≤ |wp i - u i| * ((Hmax - Hmin) / 2) :=
            mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    calc ∑ i, (wp i - u i) * (h i - mid)
        ≤ ∑ i, |wp i - u i| * ((Hmax - Hmin) / 2) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = ((1 / 2) * ∑ i, |wp i - u i|) * (Hmax - Hmin) := by
          rw [← Finset.sum_mul]
          ring
  have hdist_nonneg : 0 ≤ (1 / 2) * ∑ i, |wp i - u i| := by
    positivity
  show max 0 (E wp h - E (w b0) h)
      ≤ ((1 / 2) * ∑ i, |wp i - u i|) * (Hmax - Hmin)
  apply max_le
  · exact mul_nonneg hdist_nonneg hrange
  · linarith [hEu_le, hbound]

#print axioms directional_excess_le

end CollatzConjecture.DirectionalExcess
