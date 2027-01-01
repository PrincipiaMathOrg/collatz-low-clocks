import Collatz.Community.Ledger.HitSeriesClassWeights

/-!
# Class-box one-step growth: the target box is not invariant (lean-7e194455934f)

From n-eef0e7590b, on top of `HitSeriesClassWeights`. The weights `W β g ≥ 0` are the exact
period-18 hit-series class weights (denominator `68332056247 = 4^18-3^18`).

* `propagate_lower`: the `-inf` analogue of `HitSeriesClassWeights.propagate`. If every
  sample at a hit lies above `-N (class)`, then the series is at least `-Σ_g W β g * N g`.
  With `propagate`, this gives `sup_c(Phi_k) ≤ max_lift Σ_g W sup_g(Phi_{k-1})` and the same
  for `-inf`.
* `class5_lifts`: the class-5 unit lifts mod 27 are `2, 11, 20`.
* Target box (in units `D_{k-1}`): `sup5 = ninf5 = 11/20`, `sup3 = 1`, `ninf3 = 2/3`,
  `sup0 = ninf0 = (3/4)·11/20`, `sup1 = sup2 = ninf1 = ninf2 = (27/64)·11/20`, `sup4 = 3/4`,
  `ninf4 = 1/2`.
* `sup5_onestep`: the max over class-5 lifts of the one-step sup bound is exactly
  `1469970936099/1366641124940 = 1.075609…`, attained at lift 20.
  `ninf5_onestep`: the `-inf` side at lift 20 is `1018999370019/1366641124940 = 0.7456…`.
* `box_not_invariant`: both exceed the target `11/20`, so the target class box is not
  invariant under one step, before any division by `D_k/D_{k-1} < 1`.

The method ceiling is attained (`propagate_attained`), so this is a statement about the method.
Neither row-314 callback is touched. Collatz is not proved.
-/

namespace HitSeriesClassBox

open HitSeriesClassWeights Finset

/-- The `-inf` side of interval propagation. -/
theorem propagate_lower (β : ℕ) (h3 : β % 3 ≠ 0) (φ : ℕ → ℝ) (M : ℝ) (hM : ∀ t, |φ t| ≤ M)
    (N : ℕ → ℝ) (hN : ∀ t, hit β t → -N (cls (gam β t)) ≤ φ t) :
    -(∑ g ∈ range 6, W β g * N g) ≤ ∑' t, (3 / 4 : ℝ) ^ (t + 1) * (hitInd β t * φ t) := by
  have h := propagate β h3 (fun t => -φ t) M (fun t => by simpa using hM t) N
    (fun t ht => by have := hN t ht; linarith)
  have e : (∑' t, (3 / 4 : ℝ) ^ (t + 1) * (hitInd β t * -φ t)) =
      -∑' t, (3 / 4 : ℝ) ^ (t + 1) * (hitInd β t * φ t) := by
    rw [← tsum_neg]; congr 1; funext t; ring
  rw [e] at h
  linarith

theorem class5_lifts (β : ℕ) (hβ : β < 27) (h3 : β % 3 ≠ 0) (h5 : cls β = 5) :
    β = 2 ∨ β = 11 ∨ β = 20 := by
  interval_cases β <;> simp_all (config := {decide := true}) [cls]

/-- Target-box sup caps. -/
noncomputable def tSup (g : ℕ) : ℝ :=
  if g = 0 then 33 / 80 else if g = 1 then 297 / 1280 else if g = 2 then 297 / 1280
  else if g = 3 then 1 else if g = 4 then 3 / 4 else 11 / 20

/-- Target-box `-inf` caps. -/
noncomputable def tNinf (g : ℕ) : ℝ :=
  if g = 0 then 33 / 80 else if g = 1 then 297 / 1280 else if g = 2 then 297 / 1280
  else if g = 3 then 2 / 3 else if g = 4 then 1 / 2 else 11 / 20

theorem sup_lift2 :
    ∑ g ∈ range 6, W 2 g * tSup g = 204551465148 / 341660281235 := by
  simp only [W_eq, Finset.sum_range_succ, Finset.sum_range_zero, ind, hit, gam, cls, tSup]
  norm_num

theorem sup_lift11 :
    ∑ g ∈ range 6, W 11 g * tSup g = 175138524864 / 341660281235 := by
  simp only [W_eq, Finset.sum_range_succ, Finset.sum_range_zero, ind, hit, gam, cls, tSup]
  norm_num

theorem sup_lift20 :
    ∑ g ∈ range 6, W 20 g * tSup g = 1469970936099 / 1366641124940 := by
  simp only [W_eq, Finset.sum_range_succ, Finset.sum_range_zero, ind, hit, gam, cls, tSup]
  norm_num

theorem ninf_lift20 :
    ∑ g ∈ range 6, W 20 g * tNinf g = 1018999370019 / 1366641124940 := by
  simp only [W_eq, Finset.sum_range_succ, Finset.sum_range_zero, ind, hit, gam, cls, tNinf]
  norm_num

/-- One-step sup bound for class 5: the max over class-5 lifts is exactly
`1469970936099/1366641124940`, attained at lift 20. -/
theorem sup5_onestep :
    (∀ β, β < 27 → β % 3 ≠ 0 → cls β = 5 →
      ∑ g ∈ range 6, W β g * tSup g ≤ 1469970936099 / 1366641124940) ∧
    ∑ g ∈ range 6, W 20 g * tSup g = 1469970936099 / 1366641124940 := by
  refine ⟨fun β hβ h3 h5 => ?_, sup_lift20⟩
  rcases class5_lifts β hβ h3 h5 with rfl | rfl | rfl
  · rw [sup_lift2]; norm_num
  · rw [sup_lift11]; norm_num
  · rw [sup_lift20]

theorem ninf5_onestep :
    ∑ g ∈ range 6, W 20 g * tNinf g = 1018999370019 / 1366641124940 := ninf_lift20

/-- The target box is not invariant: the one-step class-5 sup and `-inf` bounds both exceed
`11/20`. -/
theorem box_not_invariant :
    (11 / 20 : ℝ) < ∑ g ∈ range 6, W 20 g * tSup g ∧
    (11 / 20 : ℝ) < ∑ g ∈ range 6, W 20 g * tNinf g := by
  rw [sup_lift20, ninf_lift20]; constructor <;> norm_num

end HitSeriesClassBox
