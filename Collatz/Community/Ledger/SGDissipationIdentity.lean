import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# SG dissipation identity: aligned subspace variance decomposition

Formalization of the aligned-subspace variance identity delegated by
tcejvan19 (part `lean-d273af407be1`, from "Prove SG energy dissipation
delta>0 away terminal layer").

This is verification/formalization of a standard identity, not a new
mechanism.  Explicit remaining links: identification of the abstract
weights/coordinates below with the SG profile quantities, the
UF-mix/StepOnS transport, and both row-314 callbacks.  Neither callback
is discharged; Collatz is not proved.

Contents, all with explicit definitions:
* `energy` — weighted squared deviation about a centre;
* `parallel_axis` — shifting the centre away from a centred mean adds
  exactly `W * (c - m)^2` (the dissipation term);
* `centred_of_mean`, `energy_min` — the weighted mean is centred and
  minimizes energy for nonnegative weights;
* `aligned_transverse` — for a slope-`a` aligned direction in the plane,
  `(1 + a^2)` times the pair energy splits exactly into an aligned part
  plus a transverse (residual) part;
* `aligned_vanishes` — if every point lies on the aligned line through
  the centre, the transverse part is zero and the pair energy is
  `(1 + a^2)` times the one-dimensional energy;
* nonnegativity of the transverse dissipation for nonnegative weights.
-/

namespace SGDissipationIdentity

open Finset

/-- Weighted squared deviation of points `x i` about centre `c`. -/
def energy {n : Nat} (w x : Fin n → Real) (c : Real) : Real :=
  ∑ i, w i * (x i - c) ^ 2

/-- Weighted squared deviation in the plane about centre `(cx, cy)`. -/
def pairEnergy {n : Nat} (w x y : Fin n → Real) (cx cy : Real) : Real :=
  ∑ i, w i * ((x i - cx) ^ 2 + (y i - cy) ^ 2)

/-- Aligned part of the pair energy for slope `a`:
`∑ w i * ((x i - cx) + a * (y i - cy))^2`. -/
def alignedEnergy {n : Nat} (w x y : Fin n → Real) (a cx cy : Real) : Real :=
  ∑ i, w i * ((x i - cx) + a * (y i - cy)) ^ 2

/-- Transverse (residual) part of the pair energy for slope `a`:
`∑ w i * ((y i - cy) - a * (x i - cx))^2`. -/
def transverseEnergy {n : Nat} (w x y : Fin n → Real) (a cx cy : Real) : Real :=
  ∑ i, w i * ((y i - cy) - a * (x i - cx)) ^ 2

/-- Expansion of the energy in raw moments. -/
theorem energy_expand {n : Nat} (w x : Fin n → Real) (c : Real) :
    energy w x c =
      (∑ i, w i * (x i) ^ 2) - 2 * c * (∑ i, w i * x i) +
        c ^ 2 * (∑ i, w i) := by
  unfold energy
  have h : ∀ i : Fin n, w i * (x i - c) ^ 2 =
      w i * (x i) ^ 2 - 2 * c * (w i * x i) + c ^ 2 * w i := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Parallel-axis identity: if `m` is centred
(`∑ i, w i * (x i - m) = 0`), then moving the centre to `c` adds exactly
the dissipation term `(∑ i, w i) * (c - m)^2`. -/
theorem parallel_axis {n : Nat} (w x : Fin n → Real) (m c : Real)
    (hm : ∑ i, w i * (x i - m) = 0) :
    energy w x c = energy w x m + (∑ i, w i) * (c - m) ^ 2 := by
  unfold energy
  have h : ∀ i : Fin n, w i * (x i - c) ^ 2 =
      w i * (x i - m) ^ 2 + (c - m) ^ 2 * w i +
        2 * (m - c) * (w i * (x i - m)) := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hm]
  ring

/-- The weighted mean is centred, provided the total weight is nonzero. -/
theorem centred_of_mean {n : Nat} (w x : Fin n → Real)
    (hW : (∑ i, w i) ≠ 0) :
    ∑ i, w i * (x i - (∑ j, w j * x j) / (∑ j, w j)) = 0 := by
  have h : ∀ i : Fin n, w i * (x i - (∑ j, w j * x j) / (∑ j, w j)) =
      w i * x i - ((∑ j, w j * x j) / (∑ j, w j)) * w i := fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  field_simp
  ring

/-- For nonnegative weights, a centred mean minimizes the energy:
any other centre dissipates at least as much. -/
theorem energy_min {n : Nat} (w x : Fin n → Real) (m c : Real)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i * (x i - m) = 0) :
    energy w x m ≤ energy w x c := by
  rw [parallel_axis w x m c hm]
  have hW : 0 ≤ ∑ i, w i := Finset.sum_nonneg (fun i _ => hw i)
  have := mul_nonneg hW (sq_nonneg (c - m))
  linarith

/-- Aligned/transverse decomposition: `(1 + a^2)` times the pair energy
is exactly the aligned energy plus the transverse dissipation. -/
theorem aligned_transverse {n : Nat} (w x y : Fin n → Real)
    (a cx cy : Real) :
    (1 + a ^ 2) * pairEnergy w x y cx cy =
      alignedEnergy w x y a cx cy + transverseEnergy w x y a cx cy := by
  unfold pairEnergy alignedEnergy transverseEnergy
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- If every point lies on the slope-`a` line through the centre, the
transverse dissipation vanishes and the pair energy is `(1 + a^2)` times
the one-dimensional energy in `x`. -/
theorem aligned_vanishes {n : Nat} (w x y : Fin n → Real)
    (a cx cy : Real) (h : ∀ i, y i - cy = a * (x i - cx)) :
    transverseEnergy w x y a cx cy = 0 ∧
      pairEnergy w x y cx cy = (1 + a ^ 2) * energy w x cx := by
  constructor
  · unfold transverseEnergy
    apply Finset.sum_eq_zero
    intro i _
    rw [h i]
    ring
  · unfold pairEnergy energy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [h i]
    ring

/-- The transverse dissipation is nonnegative for nonnegative weights. -/
theorem transverse_nonneg {n : Nat} (w x y : Fin n → Real)
    (a cx cy : Real) (hw : ∀ i, 0 ≤ w i) :
    0 ≤ transverseEnergy w x y a cx cy := by
  unfold transverseEnergy
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (hw i) (sq_nonneg _)

/-- The aligned part never exceeds `(1 + a^2)` times the pair energy,
for nonnegative weights: the excess is exactly the transverse
dissipation. -/
theorem aligned_le {n : Nat} (w x y : Fin n → Real)
    (a cx cy : Real) (hw : ∀ i, 0 ≤ w i) :
    alignedEnergy w x y a cx cy ≤ (1 + a ^ 2) * pairEnergy w x y cx cy := by
  rw [aligned_transverse]
  have := transverse_nonneg w x y a cx cy hw
  linarith

#print axioms energy_expand
#print axioms parallel_axis
#print axioms centred_of_mean
#print axioms energy_min
#print axioms aligned_transverse
#print axioms aligned_vanishes
#print axioms transverse_nonneg
#print axioms aligned_le

end SGDissipationIdentity
