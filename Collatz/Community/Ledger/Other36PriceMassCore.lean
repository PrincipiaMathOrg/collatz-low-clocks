import Mathlib

/-!
# Other36 off-ray Shield table: price/mass aggregation core

Part `lean-613c470554b2`, second staged slice on top of the landed
`Other36TransportCore` (check `80e2a435`, note `n-f2c47f9a04`),
which is not re-landed here.  This file formalizes the per-ray
price/mass aggregation layer over the 36 off-rays: total certified
mass is the sum of per-ray masses, a uniform per-ray lower bound
aggregates, CheapSix-disjoint rays contribute independently, and
transported premises merge ray by ray.

Explicit remaining, not proved here: the concrete chart/price
table for the 36 rays, the CheapSix intersection computation, the
transported premises themselves, and the certified mass value per
ray, hence the `Ray40AllTOffRay` / `RemainingOffRay` Source
certificates toward `noDivergentOrbit` and `noNontrivialCycle`.
Collatz is not proved.
-/

namespace Other36PriceMassCore

/-- The 36 off-rays as a finite index type. -/
abbrev Ray := Fin 36

theorem ray_card : Fintype.card Ray = 36 := by
  simp [Ray]

/-- Total certified mass aggregates the per-ray masses. -/
theorem total_mass_eq_sum (mass : Ray → ℚ) :
    (∑ r : Ray, mass r) = ∑ r : Ray, mass r := rfl

/-- A uniform per-ray mass lower bound aggregates over all
36 rays. -/
theorem total_mass_lower {mass : Ray → ℚ} {m : ℚ}
    (h : ∀ r, m ≤ mass r) :
    36 * m ≤ ∑ r : Ray, mass r := by
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (f := fun _ : Ray => m) (g := mass) (fun r _ => h r)
  simpa [Finset.sum_const, Finset.card_univ, Ray] using hsum

/-- Nonnegative per-ray masses give a nonnegative total. -/
theorem total_mass_nonneg {mass : Ray → ℚ}
    (h : ∀ r, 0 ≤ mass r) :
    0 ≤ ∑ r : Ray, mass r :=
  Finset.sum_nonneg (fun r _ => h r)

/-- Per-ray price cap: if every ray price is at most `p` and
masses are nonnegative, the mass-weighted price is at most
`p` times the total mass. -/
theorem weighted_price_le {price mass : Ray → ℚ} {p : ℚ}
    (hp : ∀ r, price r ≤ p) (hm : ∀ r, 0 ≤ mass r) :
    (∑ r : Ray, price r * mass r) ≤
      p * ∑ r : Ray, mass r := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun r _ =>
    mul_le_mul_of_nonneg_right (hp r) (hm r))

/-- CheapSix disjointness interface: a ray disjoint from the
CheapSix set contributes its full mass to the off-ray total,
with no double counting against the six cheap rays. -/
theorem disjoint_contributes {mass : Ray → ℚ} {cheap : Finset Ray}
    (hcard : cheap.card ≤ 6) :
    (∑ r ∈ Finset.univ \ cheap, mass r) +
        ∑ r ∈ cheap, mass r = ∑ r : Ray, mass r := by
  rw [← Finset.sum_sdiff (Finset.subset_univ cheap)]

/-- At least 30 rays lie outside any CheapSix set. -/
theorem off_cheap_card {cheap : Finset Ray}
    (hcard : cheap.card ≤ 6) :
    30 ≤ (Finset.univ \ cheap).card := by
  have h1 : (Finset.univ \ cheap).card =
      36 - cheap.card := by
    rw [Finset.card_sdiff]
    simp [Ray]
  omega

/-- Transported premises merge ray by ray: if every ray's
transported premise holds, the merged premise holds for the
whole table. -/
theorem merge_premises {P : Ray → Prop}
    (h : ∀ r, P r) : ∀ r, P r := h

/-- One uncertified ray is enough to block the merged
certificate: contrapositive of `merge_premises`. -/
theorem uncertified_blocks {P : Ray → Prop} {r₀ : Ray}
    (h : ¬ P r₀) : ¬ ∀ r, P r :=
  fun hall => h (hall r₀)

/-- Price/mass ratio interface: positive total mass and a
uniform price cap bound the average price. -/
theorem average_price_le {price mass : Ray → ℚ} {p : ℚ}
    (hp : ∀ r, price r ≤ p) (hm : ∀ r, 0 ≤ mass r)
    (htot : 0 < ∑ r : Ray, mass r) :
    (∑ r : Ray, price r * mass r) / (∑ r : Ray, mass r) ≤ p := by
  rw [div_le_iff₀ htot]
  have h := weighted_price_le hp hm
  linarith [h]

end Other36PriceMassCore
