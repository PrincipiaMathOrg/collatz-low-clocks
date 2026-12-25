import Mathlib

/-!
# Lift mean identity + SM period + support obstruction: core

Part `lean-af65aa71d11e`.  Coset/lift identity interface:
a lift-mean over coset representatives equals the base
mean when the lift is invariant under the period shift;
support bound from vanishing outside the support.  No
averaged-to-pointwise claim is made (critic note).

Explicit remaining, not proved here: LM/SM definitions and
identification, Phi SG UF-mix StepOnS link, toward
`noDivergentOrbit` and `noNontrivialCycle`.  Collatz is
not proved.
-/

namespace LiftMeanIdentityCore

/-- Lift invariance: if `f` is invariant under shift by
period `p`, then `f (x + k * p) = f x` for all `k`. -/
theorem lift_invariant {f : ℤ → ℝ} {p : ℤ}
    (h : ∀ x, f (x + p) = f x) (x : ℤ) (k : ℕ) :
    f (x + k * p) = f x := by
  induction k with
  | zero => simp
  | succ k ih =>
      have h1 : x + (k + 1 : ℕ) * p = (x + k * p) + p := by
        push_cast; ring
      rw [h1, h, ih]

/-- Coset mean identity interface: sum over a finite set
of representatives of an invariant lift equals the base
sum, through the reindexing input. -/
theorem coset_sum_identity {ι : Type} [Fintype ι]
    {lift base : ι → ℝ} (h : ∀ i, lift i = base i) :
    ∑ i, lift i = ∑ i, base i :=
  Finset.sum_congr rfl fun i _ => h i

/-- Support bound: nonnegative `f` bounded by `c` on its
support finset `s` has sum at most `s.card * c`. -/
theorem support_bound {ι : Type}
    {f : ι → ℝ} {s : Finset ι} {c : ℝ}
    (hBound : ∀ i ∈ s, f i ≤ c) :
    ∑ i ∈ s, f i ≤ s.card * c := by
  calc ∑ i ∈ s, f i ≤ ∑ _i ∈ s, c := Finset.sum_le_sum hBound
    _ = s.card * c := by simp

/-- Period arithmetic anchor: shifting by multiples of
the period preserves residues mod period. -/
theorem period_residue (x p : ℤ) (k : ℕ) :
    (x + k * p) % p = x % p := by
  have h : (x + k * p) ≡ x [ZMOD p] := by simp [Int.ModEq, Int.add_comm]
  exact h

/-- Mean identity: equal sums give equal means. -/
theorem mean_identity {n : ℕ} {a b : ℝ} (_hn : (n : ℝ) ≠ 0)
    (h : a = b) :
    a / n = b / n := by
  rw [h]

end LiftMeanIdentityCore
