import Mathlib

/-!
# Lift-proportion bounds (model A)

Abstract induction core of the lift-proportion lemma (source note
n-19505f6620, part lean-1cda689ec8fc): if the level-3 lift proportions
`Pi_3` are a permutation of `(192, 181, 108) / 481`, and each successive
level `Pi_{m+1}` is a convex combination of permutations of `Pi_m`
(the recursion `q^(m)[1+3b] = sum_h p_h q^(m-1)[2^h b]` induces exactly
this shape on lift proportions, with `p_h >= 0`, `sum p_h = 1`), then
for every `m >= 3`:

* `108/481 <= Pi_m t <= 192/481` for all `t`, and
* `sum_t (Pi_m t)^2 <= 13/37`.

The base arithmetic is exact:
`(192^2 + 181^2 + 108^2) / 481^2 = 81289 / 231361 = 13 / 37`.
The recursion shape and base permutation are explicit hypotheses; the
primitive-ratio conclusion `Y0 / x_m >= 0.0527875` is not formalized here.
-/

namespace LiftProportionBounds

/-- The level-3 base proportions, before permutation. -/
noncomputable def base : Fin 3 → ℝ := ![192 / 481, 181 / 481, 108 / 481]

theorem base_mem (t : Fin 3) : 108 / 481 ≤ base t ∧ base t ≤ 192 / 481 := by
  fin_cases t <;> simp [base] <;> norm_num

theorem base_sq_sum : ∑ t, (base t) ^ 2 = 13 / 37 := by
  simp [base, Fin.sum_univ_three]
  norm_num

/-- One convex-combination-of-permutations step preserves the interval
bounds and does not increase the sum of squares. -/
theorem step_preserves {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (σ : ι → Equiv.Perm (Fin 3)) (P P' : Fin 3 → ℝ)
    (hstep : ∀ t, P' t = ∑ i, w i * P (σ i t))
    (hP : ∀ t, 108 / 481 ≤ P t ∧ P t ≤ 192 / 481)
    (hSq : ∑ t, (P t) ^ 2 ≤ 13 / 37) :
    (∀ t, 108 / 481 ≤ P' t ∧ P' t ≤ 192 / 481) ∧
      ∑ t, (P' t) ^ 2 ≤ 13 / 37 := by
  constructor
  · intro t
    rw [hstep t]
    constructor
    · calc (108 / 481 : ℝ) = ∑ i, w i * (108 / 481) := by
            rw [← Finset.sum_mul, hw1, one_mul]
        _ ≤ ∑ i, w i * P (σ i t) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hP (σ i t)).1 (hw i)
    · calc ∑ i, w i * P (σ i t) ≤ ∑ i, w i * (192 / 481) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hP (σ i t)).2 (hw i)
        _ = 192 / 481 := by rw [← Finset.sum_mul, hw1, one_mul]
  · -- Jensen for x^2, then swap sums and use permutation invariance.
    have hJ : ∀ t, (P' t) ^ 2 ≤ ∑ i, w i * (P (σ i t)) ^ 2 := by
      intro t
      rw [hstep t]
      have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) :=
        Even.convexOn_pow (by decide : Even 2)
      have := hconv.map_sum_le (t := Finset.univ) (w := w)
        (p := fun i => P (σ i t))
        (fun i _ => hw i) hw1 (fun i _ => Set.mem_univ _)
      simpa [smul_eq_mul] using this
    calc ∑ t, (P' t) ^ 2 ≤ ∑ t, ∑ i, w i * (P (σ i t)) ^ 2 :=
          Finset.sum_le_sum fun t _ => hJ t
      _ = ∑ i, w i * ∑ t, (P t) ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, Equiv.sum_comp (σ i) (fun t => (P t) ^ 2)]
      _ = ∑ t, (P t) ^ 2 := by rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ 13 / 37 := hSq

/-- Main induction: base permutation at level 3 plus a
convex-combination-of-permutations step at every level `m >= 3`
gives the bounds at every level `m >= 3`. -/
theorem lift_proportion_bounds (Pi : ℕ → Fin 3 → ℝ)
    (hbase : ∃ σ : Equiv.Perm (Fin 3), ∀ t, Pi 3 t = base (σ t))
    (hstep : ∀ m, 3 ≤ m → ∃ (n : ℕ) (w : Fin n → ℝ)
        (σ : Fin n → Equiv.Perm (Fin 3)),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
          ∀ t, Pi (m + 1) t = ∑ i, w i * Pi m (σ i t)) :
    ∀ m, 3 ≤ m →
      (∀ t, 108 / 481 ≤ Pi m t ∧ Pi m t ≤ 192 / 481) ∧
        ∑ t, (Pi m t) ^ 2 ≤ 13 / 37 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
      obtain ⟨σ, hσ⟩ := hbase
      constructor
      · intro t
        rw [hσ t]
        exact base_mem (σ t)
      · have hsum : ∑ t, (Pi 3 t) ^ 2 = ∑ t, (base t) ^ 2 := by
          rw [← Equiv.sum_comp σ (fun t => (base t) ^ 2)]
          exact Finset.sum_congr rfl fun t _ => by rw [hσ t]
        rw [hsum, base_sq_sum]
  | succ m hm ih =>
      obtain ⟨n, w, σ, hw, hw1, hstep'⟩ := hstep m hm
      exact step_preserves w hw hw1 σ (Pi m) (Pi (m + 1)) hstep' ih.1 ih.2

end LiftProportionBounds

#print axioms LiftProportionBounds.lift_proportion_bounds
