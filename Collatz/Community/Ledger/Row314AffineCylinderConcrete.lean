import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-!
# Concrete simultaneous affine cylinder for b243_112 (staged slice)

Staged slice of part `lean-e59fa250a9ff`, after kelvinleung's greedy
affine-pair route (note n-5617059d7f) and the queue-blocked draft note
n-8db69127db.  For `x = 86315 + 59049 * j` and `y = 243 * x - 37`, the
two pairs `(x, 9 * x - 1)` and `(y, 3 * y + 25)` merge simultaneously
at shortcut clock `10` on the dyadic cylinder `j = 808 + 1024 * z`
(exactly verified: this is the unique such class modulo `1024`).
The extension from the base point to the whole cylinder uses the
landed affine translation identity `shortcutIterate_add_pow`.

This is not the generic greedy refinement interface, not a Paid
subprogression inside every `j = j0 + 2^m * z`, and not a discharge
of either Row314 callback: the Paid-from-mergers identification
(40 mod 256 / joint pricing) is kept as an explicit hypothesis.
-/

namespace CollatzConjecture

open Function

namespace Row314AffineCylinderConcrete

/-- A merger at clock `k` persists at every later clock. -/
theorem merge_persists {a b k : ℕ}
    (h : shortcutStep^[k] a = shortcutStep^[k] b) (m : ℕ) :
    shortcutStep^[k + m] a = shortcutStep^[k + m] b := by
  rw [Nat.add_comm k m, iterate_add_apply, iterate_add_apply, h]

/-- Affine extension of a base merger: if two arms merge at clock `k`
at the base points and their translated slopes agree, they merge at
clock `k` on the whole dyadic cylinder. -/
theorem affine_merge {k a0 b0 A B : ℕ}
    (hbase : shortcutStep^[k] a0 = shortcutStep^[k] b0)
    (hslope : shortcutSlope k a0 * A = shortcutSlope k b0 * B)
    (z : ℕ) :
    shortcutStep^[k] (a0 + 2 ^ k * (A * z)) =
      shortcutStep^[k] (b0 + 2 ^ k * (B * z)) := by
  rw [shortcutIterate_add_pow, shortcutIterate_add_pow, hbase]
  congr 1
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, hslope]

/-- First pair alone: `(x, 9 * x - 1)` merges at clock `6` on
`j = 62 + 64 * z`. -/
theorem pair1_merge_clock6 (z : ℕ) :
    let j := 62 + 64 * z
    let x := 86315 + 59049 * j
    shortcutStep^[6] x = shortcutStep^[6] (9 * x - 1) := by
  intro j x
  have hx : x = 3747353 + 2 ^ 6 * (59049 * z) := by
    simp only [x, j]; ring
  have h9x : 9 * x - 1 = 33726176 + 2 ^ 6 * (531441 * z) := by
    simp only [x, j]; omega
  rw [h9x, hx]
  exact affine_merge (by decide) (by decide) z

/-- Both pairs merge simultaneously at clock `10` on the cylinder
`j = 808 + 1024 * z`. -/
theorem both_merge_clock10 (z : ℕ) :
    let j := 808 + 1024 * z
    let x := 86315 + 59049 * j
    let y := 243 * x - 37
    shortcutStep^[10] x = shortcutStep^[10] (9 * x - 1) ∧
      shortcutStep^[10] y = shortcutStep^[10] (3 * y + 25) := by
  intro j x y
  have hx : x = 47797907 + 2 ^ 10 * (59049 * z) := by
    simp only [x, j]; ring
  have h9x : 9 * x - 1 = 430181162 + 2 ^ 10 * (531441 * z) := by
    simp only [x, j]; omega
  have hy : y = 11614891364 + 2 ^ 10 * (14348907 * z) := by
    simp only [y, x, j]; omega
  have h3y : 3 * y + 25 = 34844674117 + 2 ^ 10 * (43046721 * z) := by
    simp only [y, x, j]; omega
  constructor
  · rw [h9x, hx]
    exact affine_merge (by decide) (by decide) z
  · rw [h3y, hy]
    exact affine_merge (by decide) (by decide) z

/-- Simultaneous merger at every clock `10 + m` on the same cylinder. -/
theorem both_merge_clock_ge10 (z m : ℕ) :
    let j := 808 + 1024 * z
    let x := 86315 + 59049 * j
    let y := 243 * x - 37
    shortcutStep^[10 + m] x = shortcutStep^[10 + m] (9 * x - 1) ∧
      shortcutStep^[10 + m] y = shortcutStep^[10 + m] (3 * y + 25) := by
  intro j x y
  obtain ⟨h1, h2⟩ := both_merge_clock10 z
  exact ⟨merge_persists h1 m, merge_persists h2 m⟩

/-- Existence form of the simultaneous cylinder: some clock `k` and
residue `d < 2 ^ k` on which both pairs merge for every `z`. -/
theorem exists_simultaneous_cylinder :
    ∃ k d : ℕ, d < 2 ^ k ∧ ∀ z : ℕ,
      let j := d + 2 ^ k * z
      let x := 86315 + 59049 * j
      let y := 243 * x - 37
      shortcutStep^[k] x = shortcutStep^[k] (9 * x - 1) ∧
        shortcutStep^[k] y = shortcutStep^[k] (3 * y + 25) := by
  refine ⟨10, 808, by norm_num, fun z => ?_⟩
  exact both_merge_clock10 z

/-- Paid corollary under the explicit Paid-from-mergers hypothesis:
if simultaneous merger at clock `10` implies `P j` for every `j`,
then `P` holds on the whole cylinder `j = 808 + 1024 * z`.  The
identification of `P` with an actual Paid predicate (40 mod 256 /
joint pricing) is not proved here. -/
theorem paid_on_cylinder_of_mergers {P : ℕ → Prop}
    (hP : ∀ j : ℕ,
      let x := 86315 + 59049 * j
      let y := 243 * x - 37
      shortcutStep^[10] x = shortcutStep^[10] (9 * x - 1) →
      shortcutStep^[10] y = shortcutStep^[10] (3 * y + 25) → P j)
    (z : ℕ) : P (808 + 1024 * z) := by
  obtain ⟨h1, h2⟩ := both_merge_clock10 z
  exact hP (808 + 1024 * z) h1 h2

end Row314AffineCylinderConcrete

end CollatzConjecture
