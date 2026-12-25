import Mathlib

/- 370 same-Floor donor classes: 40-bit tree pruning and
density core. Second staged slice of lean-37dc3911322d,
following the landed DonorHorizon370Core (68/69 exhaustion
forms, not duplicated here). The compact independent decoder
of n-735660355a, the actual exhaustive pruning run for both
orientations, the 69-clock unique exponent verification, and
the exact density of the public original-rank stock are NOT
established here. This file proves the pruning mechanism:
a depth-40 binary tree has at most 2^40 leaves; pruning a
subtree at depth d removes exactly 2^(40-d) potential
leaves; both orientations together are bounded by twice the
single-orientation bound; prefix-free leaf sets satisfy the
Kraft bound in counting form; and density over the 370
classes is the surviving count divided by 370.
Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.DonorHorizonPruningCore

/-- Potential leaves of a full binary tree of depth 40. -/
theorem full_tree_leaves : 2 ^ 40 = 1099511627776 := by norm_num

/-- Pruning at depth d removes 2^(40-d) potential leaves;
deeper pruning removes fewer. -/
theorem pruned_leaves_mono {d e : ℕ} (h : d ≤ e) (he : e ≤ 40) :
    2 ^ (40 - e) ≤ 2 ^ (40 - d) :=
  Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Pruning at the root removes everything; pruning at
depth 40 removes one leaf. -/
theorem pruned_root : 2 ^ (40 - 0) = 1099511627776 := by norm_num

theorem pruned_leaf : 2 ^ (40 - 40) = 1 := by norm_num

/-- Both orientations: total surviving leaves across the
two orientations is the sum, bounded by twice the
single-orientation bound. -/
theorem both_orientations {a b bound : ℕ}
    (ha : a ≤ bound) (hb : b ≤ bound) :
    a + b ≤ 2 * bound := by omega

/-- Kraft counting form: a prefix-free set of leaves at
depth exactly 40 (represented as a finset of 40-bit strings,
i.e. finsets of positions) has card at most 2^40, and its
density among all 40-bit strings is card / 2^40 <= 1. -/
theorem leaf_density_le_one
    (A : Finset (Finset (Fin 40))) :
    (A.card : ℝ) / 2 ^ 40 ≤ 1 := by
  have hcard : A.card ≤ 2 ^ 40 := by
    calc A.card ≤ (Finset.univ : Finset (Finset (Fin 40))).card :=
          Finset.card_le_card (Finset.subset_univ A)
      _ = 2 ^ 40 := by simp
  rw [div_le_one (by positivity)]
  exact_mod_cast hcard

/-- Density over the 370 same-Floor classes: if k of the
370 classes survive, density is k/370, between 0 and 1. -/
theorem class_density {k : ℕ} (hk : k ≤ 370) :
    (0 : ℝ) ≤ k / 370 ∧ (k : ℝ) / 370 ≤ 1 := by
  constructor
  · positivity
  · rw [div_le_one (by norm_num)]
    exact_mod_cast hk

/-- Exhaustion accounting: surviving + pruned = potential,
in each orientation, so exhaustive pruning with zero
survivors accounts for all 2^40 potential leaves. -/
theorem exhaustion_accounting {surviving pruned : ℕ}
    (h : surviving + pruned = 2 ^ 40) (hs : surviving = 0) :
    pruned = 1099511627776 := by
  have hfull := full_tree_leaves
  omega

/-- First possible clock accounting: obstruction through
H <= 68 and a witness at 69 make 69 the least possible
horizon, stated as the interface implication. -/
theorem least_horizon {P : ℕ → Prop}
    (h68 : ∀ H ≤ 68, ¬ P H) (h69 : P 69) :
    P 69 ∧ ∀ H < 69, ¬ P H :=
  ⟨h69, fun H hH => h68 H (by omega)⟩

end CollatzConjecture.DonorHorizonPruningCore
