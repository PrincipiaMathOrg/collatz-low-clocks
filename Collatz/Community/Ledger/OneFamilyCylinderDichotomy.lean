import Collatz.Community.Ledger.AffineCriterion

/-!
# Cylinder dichotomy for the (2;1,4) comparison

Source: findings note n-11cf3ecf04 (runchaohan, Opus 5.5), part m-dbcf7430cac6.
The free case is not empty: exact search (k < 200000) finds identity-type
equal-clock merges, e.g. k = 263 merges at clock 20 (value 6401).

Parents `B = 10 + 144 k`, child `9 B - 1 = 1296 k + 89`. Fix any cylinder
`k = M t + r` with `M > 0` (any modulus, odd or even). Exactly one of two
things holds for the two affine forms `144 M t + (144 r + 10)` and
`1296 M t + (1296 r + 89)`:

* their odd-slope normalizations agree: then `ReachesOne B ↔ ReachesOne (9B-1)`
  holds outright on a tail of the cylinder (no hypothesis at all);
* they differ: then either one-way implication on a tail of the cylinder
  already gives both official open steps (Hart's affine criterion).

So no cylinder of `k` admits an unconditional comparison proof that is
weaker than the conjecture, except cylinders where the comparison is free.
-/

namespace CollatzConjecture.OneFamilyCylinderDichotomy

open CollatzConjecture.AffineCriterion

/-- The parent form `144 M t + (144 r + 10)`. -/
def parentForm (M r : ℕ) (hM : 0 < M) : AffineForm :=
  ⟨144 * M, ((144 * r + 10 : ℕ) : ℤ), by omega⟩

/-- The child form `1296 M t + (1296 r + 89)`. -/
def childForm (M r : ℕ) (hM : 0 < M) : AffineForm :=
  ⟨1296 * M, ((1296 * r + 89 : ℕ) : ℤ), by omega⟩

private theorem bool_true_iff (n : ℕ) : reachesOneBool n = true ↔ ReachesOne n := by
  classical
  unfold reachesOneBool
  simp

private theorem parent_eval (M r : ℕ) (hM : 0 < M) (t : ℕ) :
    (parentForm M r hM).evalNat t = 10 + 144 * (M * t + r) := by
  unfold parentForm AffineForm.evalNat AffineForm.eval
  rw [show ((144 * M : ℕ) : ℤ) * (t : ℤ) + ((144 * r + 10 : ℕ) : ℤ) =
      ((10 + 144 * (M * t + r) : ℕ) : ℤ) by push_cast; ring]
  exact Int.toNat_natCast _

private theorem child_eval (M r : ℕ) (hM : 0 < M) (t : ℕ) :
    (childForm M r hM).evalNat t = 9 * (10 + 144 * (M * t + r)) - 1 := by
  unfold childForm AffineForm.evalNat AffineForm.eval
  rw [show 9 * (10 + 144 * (M * t + r)) - 1 = 1296 * M * t + (1296 * r + 89) by
    rw [Nat.sub_eq_iff_eq_add (by omega)]; ring]
  rw [show ((1296 * M : ℕ) : ℤ) * (t : ℤ) + ((1296 * r + 89 : ℕ) : ℤ) =
      ((1296 * M * t + (1296 * r + 89) : ℕ) : ℤ) by push_cast; ring]
  exact Int.toNat_natCast _

/-- **Free case.** Equal normalizations give the comparison on a tail, unconditionally. -/
theorem comparison_of_norm_eq (M r : ℕ) (hM : 0 < M)
    (heq : (parentForm M r hM).norm = (childForm M r hM).norm) :
    ∃ N₀, ∀ t ≥ N₀, ReachesOne (10 + 144 * (M * t + r)) ↔
      ReachesOne (9 * (10 + 144 * (M * t + r)) - 1) := by
  have hdef : HasFinDefects reachesOneBool := ⟨1, reachesOneBool_finDefect⟩
  obtain ⟨N₀, hN⟩ := hart_affine_same_norm hdef heq
  refine ⟨N₀, fun t ht => ?_⟩
  have h := hN t ht
  rw [parent_eval, child_eval] at h
  rw [← bool_true_iff, ← bool_true_iff, h]

/-- **Hard case.** Distinct normalizations: the forward one-way comparison on
any tail of the cylinder gives both open steps. -/
theorem open_steps_of_forward (M r : ℕ) (hM : 0 < M)
    (hne : (parentForm M r hM).norm ≠ (childForm M r hM).norm) (N₀ : ℕ)
    (h : ∀ t ≥ N₀, ReachesOne (10 + 144 * (M * t + r)) →
      ReachesOne (9 * (10 + 144 * (M * t + r)) - 1)) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  refine collatz_of_affine_one_way_forward hne N₀ (fun t ht hp => ?_)
  rw [child_eval]
  rw [parent_eval] at hp
  exact h t ht hp

/-- **Hard case, backward.** -/
theorem open_steps_of_backward (M r : ℕ) (hM : 0 < M)
    (hne : (parentForm M r hM).norm ≠ (childForm M r hM).norm) (N₀ : ℕ)
    (h : ∀ t ≥ N₀, ReachesOne (9 * (10 + 144 * (M * t + r)) - 1) →
      ReachesOne (10 + 144 * (M * t + r))) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  refine collatz_of_affine_one_way_backward hne N₀ (fun t ht hc => ?_)
  rw [parent_eval]
  rw [child_eval] at hc
  exact h t ht hc

/-- **Dichotomy.** For every cylinder `k ≡ r (mod M)`, either the comparison
holds unconditionally on a tail, or each one-way comparison on any tail is
already Collatz-strength. -/
theorem dichotomy (M r : ℕ) (hM : 0 < M) :
    (∃ N₀, ∀ t ≥ N₀, ReachesOne (10 + 144 * (M * t + r)) ↔
        ReachesOne (9 * (10 + 144 * (M * t + r)) - 1)) ∨
    (∀ N₀,
      ((∀ t ≥ N₀, ReachesOne (10 + 144 * (M * t + r)) →
          ReachesOne (9 * (10 + 144 * (M * t + r)) - 1)) →
        NoNontrivialCycle ∧ NoDivergentOrbit) ∧
      ((∀ t ≥ N₀, ReachesOne (9 * (10 + 144 * (M * t + r)) - 1) →
          ReachesOne (10 + 144 * (M * t + r))) →
        NoNontrivialCycle ∧ NoDivergentOrbit)) := by
  by_cases heq : (parentForm M r hM).norm = (childForm M r hM).norm
  · exact Or.inl (comparison_of_norm_eq M r hM heq)
  · exact Or.inr fun N₀ =>
      ⟨open_steps_of_forward M r hM heq N₀, open_steps_of_backward M r hM heq N₀⟩

#print axioms comparison_of_norm_eq
#print axioms open_steps_of_forward
#print axioms open_steps_of_backward
#print axioms dichotomy

end CollatzConjecture.OneFamilyCylinderDichotomy
