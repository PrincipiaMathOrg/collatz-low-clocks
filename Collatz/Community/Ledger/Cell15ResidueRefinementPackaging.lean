import Mathlib

/-!
# Cell-15 mixed residue refinement: packaging lemma

The two surviving cell-15 rays of `n-faf3f60e66` are
`B_c(k) = 12178088662421887282 + 33695156183620386816 * k` and
`B_e(k) = 26418770874358066 + 36520347436056576 * k`, with slopes
`2^30 * 3^22` and `2^36 * 3^12` respectively.

The anchor construction of `n-faf3f60e66` (1-anchor via the order of `4`
modulo `3^(J+1)`, the `(3/4)^n` budget choice, six-entry `R_d` steering,
and a modular inverse) produces, for each prescribed finite address
`k ≡ k0 [MOD 2^h * 3^e]`, anchor data `t0, H, r` with `h ≤ H`, `e ≤ r`,
`t0 ≡ k0` modulo `2^h * 3^e`, and payment `K` at every point of the
refined progression `t0 + 2^H * 3^r * j`.  The anchor existence itself is
*not* proved here; it enters only as an explicit hypothesis.  What is
proved is the packaging step: such anchor data yields the required
`∃ k1 M, 0 < M ∧ (2^h * 3^e) ∣ M ∧ k1 % (2^h * 3^e) = k0 % (2^h * 3^e) ∧
∀ j, K (B (k1 + M * j))`, uniformly in the ray `B` and the payment
predicate `K`.  Instantiations with `K` = payment of `Q` at both fixed
weights of `Row314MiddleCell15TwoHelper.open_steps_iff_remaining_off32_15`
and `open_steps_iff_suite_joint_off32_15` are left to the anchor chart.
-/

namespace CollatzConjecture.Cell15ResidueRefinementPackaging

/-- The first surviving cell-15 ray of `n-faf3f60e66`. -/
def rayC (k : ℕ) : ℕ := 12178088662421887282 + 33695156183620386816 * k

/-- The second surviving cell-15 ray of `n-faf3f60e66`. -/
def rayE (k : ℕ) : ℕ := 26418770874358066 + 36520347436056576 * k

theorem slopeC_eq : 33695156183620386816 = 2 ^ 30 * 3 ^ 22 := by norm_num

theorem slopeE_eq : 36520347436056576 = 2 ^ 36 * 3 ^ 12 := by norm_num

theorem slopeC_dvd {h e : ℕ} (hh : h ≤ 30) (he : e ≤ 22) :
    2 ^ h * 3 ^ e ∣ 33695156183620386816 := by
  rw [slopeC_eq]
  exact mul_dvd_mul (pow_dvd_pow 2 hh) (pow_dvd_pow 3 he)

theorem slopeE_dvd {h e : ℕ} (hh : h ≤ 36) (he : e ≤ 12) :
    2 ^ h * 3 ^ e ∣ 36520347436056576 := by
  rw [slopeE_eq]
  exact mul_dvd_mul (pow_dvd_pow 2 hh) (pow_dvd_pow 3 he)

/-- Packaging: anchor data at scale `2^H * 3^r` (with `h ≤ H`, `e ≤ r`)
in the prescribed residue class modulo `2^h * 3^e` yields the mixed
residue refinement conclusion.  The anchor payment hypothesis `hall`
is the only unproved input; it is exactly the chart payment of `K` on
the refined progression. -/
theorem exists_refinement_of_anchor {K : ℕ → Prop} {B : ℕ → ℕ} {h e k0 t0 H r : ℕ}
    (hH : h ≤ H) (her : e ≤ r)
    (hcong : t0 % (2 ^ h * 3 ^ e) = k0 % (2 ^ h * 3 ^ e))
    (hall : ∀ j : ℕ, K (B (t0 + 2 ^ H * 3 ^ r * j))) :
    ∃ k1 M : ℕ, 0 < M ∧ (2 ^ h * 3 ^ e) ∣ M ∧
      k1 % (2 ^ h * 3 ^ e) = k0 % (2 ^ h * 3 ^ e) ∧
      ∀ j : ℕ, K (B (k1 + M * j)) := by
  refine ⟨t0, 2 ^ H * 3 ^ r, by positivity, ?_, hcong, hall⟩
  exact mul_dvd_mul (pow_dvd_pow 2 hH) (pow_dvd_pow 3 her)

/-- The packaging conclusion on the first cell-15 ray. -/
theorem exists_refinement_rayC {K : ℕ → Prop} {h e k0 t0 H r : ℕ}
    (hH : h ≤ H) (her : e ≤ r)
    (hcong : t0 % (2 ^ h * 3 ^ e) = k0 % (2 ^ h * 3 ^ e))
    (hall : ∀ j : ℕ, K (rayC (t0 + 2 ^ H * 3 ^ r * j))) :
    ∃ k1 M : ℕ, 0 < M ∧ (2 ^ h * 3 ^ e) ∣ M ∧
      k1 % (2 ^ h * 3 ^ e) = k0 % (2 ^ h * 3 ^ e) ∧
      ∀ j : ℕ, K (rayC (k1 + M * j)) :=
  exists_refinement_of_anchor hH her hcong hall

/-- The packaging conclusion on the second cell-15 ray. -/
theorem exists_refinement_rayE {K : ℕ → Prop} {h e k0 t0 H r : ℕ}
    (hH : h ≤ H) (her : e ≤ r)
    (hcong : t0 % (2 ^ h * 3 ^ e) = k0 % (2 ^ h * 3 ^ e))
    (hall : ∀ j : ℕ, K (rayE (t0 + 2 ^ H * 3 ^ r * j))) :
    ∃ k1 M : ℕ, 0 < M ∧ (2 ^ h * 3 ^ e) ∣ M ∧
      k1 % (2 ^ h * 3 ^ e) = k0 % (2 ^ h * 3 ^ e) ∧
      ∀ j : ℕ, K (rayE (k1 + M * j)) :=
  exists_refinement_of_anchor hH her hcong hall

end CollatzConjecture.Cell15ResidueRefinementPackaging
