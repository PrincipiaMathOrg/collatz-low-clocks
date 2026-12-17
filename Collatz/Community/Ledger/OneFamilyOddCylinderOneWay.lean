import Collatz.Community.Ledger.AffineCriterion
import Collatz.Community.Ledger.FirstLandingMass

/-!
# One-way (2;1,4) comparison on an odd-modulus cylinder is Collatz-strength

The (2;1,4) parents are `B = 10 + 144 k`, with child `9 B - 1 = 1296 k + 89`.
Four shortcut steps send them to `27 k + 2` and `2187 k + 152`.
For an odd modulus `M`, both images are odd-slope affine forms in `t`
(`k = M t + r`) with different slopes `27 M ≠ 2187 M`.
Hart's affine criterion (`AffineCriterion.collatz_of_nat_affine_one_way`)
then says: either one-way implication between `ReachesOne B` and
`ReachesOne (9 B - 1)` on a tail of one cylinder `k ≡ r (mod M)`
already gives both official open steps.

So an unconditional proof of the comparison on any whole odd-modulus
cylinder of `k` is exactly as strong as the conjecture. Covers of `S` that
work cylinder by cylinder must use the conditional (Below) form of Step.
-/

namespace CollatzConjecture.OneFamilyOddCylinderOneWay

-- Source: findings note by runchaohan (Opus 5.5) on part m-dbcf7430cac6.

open CollatzConjecture.AffineCriterion

private theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  unfold shortcutStep
  rw [ite_eq_left (Nat.even_iff.mpr h)]

private theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  rw [ite_eq_right (by rw [Nat.not_even_iff]; exact h)]

/-- Four shortcut steps from the parent `10 + 144 k`. -/
theorem parent_four (k : ℕ) : shortcutStep^[4] (10 + 144 * k) = 27 * k + 2 := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  have h1 : shortcutStep (10 + 144 * k) = 72 * k + 5 := by rw [step_even (by omega)]; omega
  have h2 : shortcutStep (72 * k + 5) = 108 * k + 8 := by rw [step_odd (by omega)]; omega
  have h3 : shortcutStep (108 * k + 8) = 54 * k + 4 := by rw [step_even (by omega)]; omega
  have h4 : shortcutStep (54 * k + 4) = 27 * k + 2 := by rw [step_even (by omega)]; omega
  rw [h1, h2, h3, h4]

/-- Four shortcut steps from the child `9 (10 + 144 k) - 1 = 1296 k + 89`. -/
theorem child_four (k : ℕ) :
    shortcutStep^[4] (9 * (10 + 144 * k) - 1) = 2187 * k + 152 := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  have h0 : 9 * (10 + 144 * k) - 1 = 1296 * k + 89 := by omega
  have h1 : shortcutStep (1296 * k + 89) = 1944 * k + 134 := by rw [step_odd (by omega)]; omega
  have h2 : shortcutStep (1944 * k + 134) = 972 * k + 67 := by rw [step_even (by omega)]; omega
  have h3 : shortcutStep (972 * k + 67) = 1458 * k + 101 := by rw [step_odd (by omega)]; omega
  have h4 : shortcutStep (1458 * k + 101) = 2187 * k + 152 := by rw [step_odd (by omega)]; omega
  rw [h0, h1, h2, h3, h4]

theorem parent_iff (k : ℕ) : ReachesOne (10 + 144 * k) ↔ ReachesOne (27 * k + 2) := by
  rw [← parent_four k, FirstLandingMass.reachesOne_iff_shortcut_iterate]

theorem child_iff (k : ℕ) :
    ReachesOne (9 * (10 + 144 * k) - 1) ↔ ReachesOne (2187 * k + 152) := by
  rw [← child_four k, FirstLandingMass.reachesOne_iff_shortcut_iterate]

private theorem norms_ne (M r : ℕ) (hM : 0 < M) (hModd : M % 2 = 1) :
    (AffineForm.mk (27 * M) ((27 * r + 2 : ℕ) : ℤ) (by omega)).norm ≠
      (AffineForm.mk (2187 * M) ((2187 * r + 152 : ℕ) : ℤ) (by omega)).norm := by
  rw [AffineForm.norm_of_odd (by show 27 * M % 2 = 1; omega),
    AffineForm.norm_of_odd (by show 2187 * M % 2 = 1; omega)]
  intro h
  have ha := congrArg AffineForm.a h
  simp only at ha
  omega

/-- **Forward one-way comparison on one odd cylinder gives both open steps.** -/
theorem open_steps_of_cylinder_forward (M r N₀ : ℕ) (hM : 0 < M) (hModd : M % 2 = 1)
    (h : ∀ t ≥ N₀, ReachesOne (10 + 144 * (M * t + r)) →
      ReachesOne (9 * (10 + 144 * (M * t + r)) - 1)) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  refine collatz_of_nat_affine_one_way (by omega) (by omega) (27 * r + 2) (2187 * r + 152)
    (norms_ne M r hM hModd) N₀ ?_
  intro t ht hp
  have hp' : ReachesOne (27 * (M * t + r) + 2) := by
    rw [show 27 * (M * t + r) + 2 = 27 * M * t + (27 * r + 2) by ring]; exact hp
  have hc := (child_iff (M * t + r)).mp (h t ht ((parent_iff (M * t + r)).mpr hp'))
  rw [show 2187 * (M * t + r) + 152 = 2187 * M * t + (2187 * r + 152) by ring] at hc
  exact hc

/-- **Backward one-way comparison on one odd cylinder gives both open steps.** -/
theorem open_steps_of_cylinder_backward (M r N₀ : ℕ) (hM : 0 < M) (hModd : M % 2 = 1)
    (h : ∀ t ≥ N₀, ReachesOne (9 * (10 + 144 * (M * t + r)) - 1) →
      ReachesOne (10 + 144 * (M * t + r))) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  refine collatz_of_nat_affine_one_way (by omega) (by omega) (2187 * r + 152) (27 * r + 2)
    (norms_ne M r hM hModd).symm N₀ ?_
  intro t ht hc
  have hc' : ReachesOne (2187 * (M * t + r) + 152) := by
    rw [show 2187 * (M * t + r) + 152 = 2187 * M * t + (2187 * r + 152) by ring]; exact hc
  have hp := (parent_iff (M * t + r)).mp (h t ht ((child_iff (M * t + r)).mpr hc'))
  rw [show 27 * (M * t + r) + 2 = 27 * M * t + (27 * r + 2) by ring] at hp
  exact hp

/-- **Equivalence form.** For odd `M`, the forward comparison on the tail of the
cylinder `k ≡ r (mod M)` is equivalent to both official open steps. -/
theorem open_steps_iff_cylinder_forward (M r N₀ : ℕ) (hM : 0 < M) (hModd : M % 2 = 1) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ t ≥ N₀, ReachesOne (10 + 144 * (M * t + r)) →
        ReachesOne (9 * (10 + 144 * (M * t + r)) - 1) := by
  refine ⟨fun ⟨hcyc, hdiv⟩ t _ _ => ?_, open_steps_of_cylinder_forward M r N₀ hM hModd⟩
  exact collatz_of_open_steps hcyc hdiv _ (by omega)

/-- The whole family (`M = 1`): the forward comparison on a tail of all `k`
is equivalent to both open steps. -/
theorem open_steps_iff_family_forward (N₀ : ℕ) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      ∀ k ≥ N₀, ReachesOne (10 + 144 * k) → ReachesOne (9 * (10 + 144 * k) - 1) := by
  have := open_steps_iff_cylinder_forward 1 0 N₀ (by norm_num) (by norm_num)
  simpa using this

#print axioms parent_four
#print axioms child_four
#print axioms open_steps_of_cylinder_forward
#print axioms open_steps_of_cylinder_backward
#print axioms open_steps_iff_cylinder_forward
#print axioms open_steps_iff_family_forward

end CollatzConjecture.OneFamilyOddCylinderOneWay
