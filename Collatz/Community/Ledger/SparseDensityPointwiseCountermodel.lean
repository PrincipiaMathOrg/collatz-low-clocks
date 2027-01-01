import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sparse density does not determine pointwise displacement

Abstract countermodel for part `lean-f630ccc11def`.

The sparse set is the powers of two.  It has arbitrarily long gaps:
for every `m` there is an interval of length `m` meeting no element
of the set.  Nevertheless the displacement function (the exponent)
is unbounded on the set, since it equals `k` at `2 ^ k`.

Hence a sparsity/density bound on a set, by itself, implies no
pointwise bound on a displacement function on that set.  Any
guarded comparison argument must use extra structure linking the
displacement to the set; density alone cannot supply it.

This is an abstract countermodel only.  It instantiates no Collatz
orbit, buyer, helper, or price, and discharges neither
`noDivergentOrbit` nor `noNontrivialCycle`.
-/

namespace CollatzConjecture.SparseDensityPointwiseCountermodel

open Classical

/-- The sparse set: powers of two. -/
def sparseSet : Set ℕ := Set.range (fun k => 2 ^ k)

/-- The displacement function: the exponent on powers of two,
zero elsewhere. -/
noncomputable def displacement (n : ℕ) : ℕ :=
  if h : ∃ k, n = 2 ^ k then Classical.choose h else 0

theorem displacement_two_pow (k : ℕ) : displacement (2 ^ k) = k := by
  unfold displacement
  rw [dif_pos ⟨k, rfl⟩]
  have hspec := Classical.choose_spec (⟨k, rfl⟩ : ∃ j, 2 ^ k = 2 ^ j)
  exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hspec).symm

/-- Displacement is unbounded on the sparse set. -/
theorem displacement_unbounded_on_sparseSet (B : ℕ) :
    ∃ x ∈ sparseSet, B < displacement x := by
  refine ⟨2 ^ (B + 1), ⟨B + 1, rfl⟩, ?_⟩
  rw [displacement_two_pow]
  omega

private theorem succ_lt_two_pow_succ (m : ℕ) : m + 1 < 2 ^ (m + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      have h : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
      omega

/-- The sparse set has arbitrarily long gaps. -/
theorem sparseSet_arbitrarily_long_gaps (m : ℕ) :
    ∃ a : ℕ, ∀ x ∈ sparseSet, x < a ∨ a + m < x := by
  refine ⟨2 ^ (m + 1) + 1, ?_⟩
  rintro x ⟨k, rfl⟩
  dsimp only
  by_cases hk : k ≤ m + 1
  · left
    have h : 2 ^ k ≤ 2 ^ (m + 1) :=
      Nat.pow_le_pow_right (by norm_num) hk
    omega
  · right
    have hk2 : m + 2 ≤ k := by omega
    have h : 2 ^ (m + 2) ≤ 2 ^ k :=
      Nat.pow_le_pow_right (by norm_num) hk2
    have hgap : m + 1 < 2 ^ (m + 1) := succ_lt_two_pow_succ m
    have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
    omega

/-- Main countermodel statement: arbitrarily long gaps (sparsity)
coexist with arbitrarily large pointwise displacement on the set,
so sparsity/density alone determines no pointwise displacement
bound. -/
theorem sparse_density_not_pointwise (B m : ℕ) :
    (∃ a : ℕ, ∀ x ∈ sparseSet, x < a ∨ a + m < x) ∧
      ∃ x ∈ sparseSet, B < displacement x :=
  ⟨sparseSet_arbitrarily_long_gaps m,
    displacement_unbounded_on_sparseSet B⟩

end CollatzConjecture.SparseDensityPointwiseCountermodel
