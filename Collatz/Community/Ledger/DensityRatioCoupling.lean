import Mathlib

/-! Density-ratio coupling lemma (delegate lean-4a80ec063b3e;
source thinking-d n-47a206b9b8). Abstract finite lemma,
explicit hypotheses, no census values. Single cell i fixed;
shards b range over a nonempty finite type. Draft lean-h 2026-12-17. -/

namespace DensityRatioCoupling

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- (1a) ubar = r * U from the definitions alpha = alpha0*ubar/U
and r = alpha/alpha0, alpha0 > 0, U > 0. -/
theorem ubar_eq_r_mul_U {a0 ubar U r : ℚ} (ha0 : 0 < a0)
    (hU : 0 < U) (hr : r = (a0 * ubar / U) / a0) :
    ubar = r * U := by
  rw [hr]; field_simp

/-- (1b) U bounds and ratio bound. rmin/rmax are attained
values of r, every r b lies between them, every ubar b = r b * U
lies in [1/R, R], R >= 1, rmin > 0, U > 0. Then
1/(R*rmin) <= U <= R/rmax and rmax/rmin <= R^2. -/
theorem U_bounds_and_ratio {R U rmin rmax : ℚ} {r ubar : ι → ℚ}
    (hR : 1 ≤ R) (hU : 0 < U) (hrmin : 0 < rmin)
    (hmin_att : ∃ b, r b = rmin) (hmax_att : ∃ b, r b = rmax)
    (hubar : ∀ b, ubar b = r b * U)
    (hband : ∀ b, 1 / R ≤ ubar b ∧ ubar b ≤ R) :
    1 / (R * rmin) ≤ U ∧ U ≤ R / rmax ∧ rmax / rmin ≤ R ^ 2 := by
  obtain ⟨bmin, hbmin⟩ := hmin_att
  obtain ⟨bmax, hbmax⟩ := hmax_att
  have hRpos : (0 : ℚ) < R := lt_of_lt_of_le one_pos hR
  have hrmax : 0 < rmax := by
    have h1 := (hband bmax).1
    rw [hubar bmax, hbmax] at h1
    have : (0 : ℚ) < rmax * U := lt_of_lt_of_le (by positivity) h1
    exact (mul_pos_iff_of_pos_right hU).mp this
  have hlow : 1 / R ≤ rmin * U := by
    have h1 := (hband bmin).1; rwa [hubar bmin, hbmin] at h1
  have hhigh : rmax * U ≤ R := by
    have h2 := (hband bmax).2; rwa [hubar bmax, hbmax] at h2
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity : (0 : ℚ) < R * rmin)]
    have := mul_le_mul_of_nonneg_left hlow (le_of_lt hRpos)
    rw [mul_one_div_cancel (ne_of_gt hRpos)] at this
    linarith [this]
  · rw [le_div_iff₀ hrmax]; linarith [hhigh]
  · rw [div_le_iff₀ hrmin]
    have h3 : rmax * U ≤ R ^ 2 * (rmin * U) := by
      have h4 : R ^ 2 * (rmin * U) ≥ R ^ 2 * (1 / R) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
      have h5 : R ^ 2 * (1 / R : ℚ) = R := by field_simp
      linarith [hhigh, h4, h5.le]
    have := le_of_mul_le_mul_right (by linarith [h3] : rmax * U ≤ (R ^ 2 * rmin) * U) hU
    linarith [this]

/-- (2) Converse realizability: if every r b lies in
[rmin, rmax], rmin > 0, and U lies in [1/(R*rmin), R/rmax],
then ubar b := r b * U lies in [1/R, R] for every b. -/
theorem realizable {R U rmin rmax : ℚ} {r : ι → ℚ}
    (hR : 1 ≤ R) (hrmin : 0 < rmin) (hrmax : 0 < rmax)
    (hr : ∀ b, rmin ≤ r b ∧ r b ≤ rmax)
    (hUlow : 1 / (R * rmin) ≤ U) (hUhigh : U ≤ R / rmax) :
    ∀ b, 1 / R ≤ r b * U ∧ r b * U ≤ R := by
  intro b
  have hRpos : (0 : ℚ) < R := lt_of_lt_of_le one_pos hR
  have hU : 0 < U := lt_of_lt_of_le (by positivity) hUlow
  constructor
  · have h1 : rmin * U ≤ r b * U :=
      mul_le_mul_of_nonneg_right (hr b).1 (le_of_lt hU)
    have h2 : (1 : ℚ) / R ≤ rmin * U := by
      have heq : (1 : ℚ) / R = rmin * (1 / (R * rmin)) := by
        field_simp
      rw [heq]
      exact mul_le_mul_of_nonneg_left hUlow (le_of_lt hrmin)
    linarith [h1, h2]
  · have h1 : r b * U ≤ rmax * U :=
      mul_le_mul_of_nonneg_right (hr b).2 (le_of_lt hU)
    have h2 : rmax * U ≤ R := by
      have h3 := (le_div_iff₀ hrmax).mp hUhigh
      have h4 : U * rmax = rmax * U := mul_comm U rmax
      linarith [h3, h4]
    linarith [h1, h2]

/-- (3) wp transfer: if wp_pool i = a * (mu0 i * phi i) and
wp_route i = b * (mu0 i * U i * phi_route i) with a != 0 and
phi i != 0, then wp_route i = (b/a) * (wp_pool i * U i *
(phi_route i / phi i)) for every i. -/
theorem wp_route_formula {κ : Type*} {wp_pool wp_route mu0 phi phi_route U : κ → ℚ}
    {a b : ℚ} (ha : a ≠ 0)
    (hpool : ∀ i, wp_pool i = a * (mu0 i * phi i))
    (hroute : ∀ i, wp_route i = b * (mu0 i * U i * phi_route i))
    (hphi : ∀ i, phi i ≠ 0) :
    ∀ i, wp_route i
      = (b / a) * (wp_pool i * U i * (phi_route i / phi i)) := by
  intro i
  rw [hroute i, hpool i]
  have hphi_i := hphi i
  field_simp

#print axioms ubar_eq_r_mul_U
#print axioms U_bounds_and_ratio
#print axioms realizable
#print axioms wp_route_formula

end DensityRatioCoupling
