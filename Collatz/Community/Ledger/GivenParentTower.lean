import Mathlib
import Collatz.Community.Ledger.TriplingSparseUpperReceiver

/-! # Given-parent form of the variable-prefix return (n-b7b10cd6d8)

For a *given* parent `B`, `TriplingSparseUpperReceiver.inverse_prefix` always supplies a prefix
from a node `z + 2^g s` to `6B - 1` at every depth `h ≥ 1` (centre `(6B-1) % 3^h`,
`s = (6B-1) / 3^h`). The odd tower above that node exists exactly on one residue class of
`s` modulo `3^N`. -/

namespace CollatzConjecture.GivenParentTower

open Function TriplingSparseWitness

/-- The odd-tower condition `3^N ∣ z + 1 + 2^g s` selects exactly one residue class of `s`
modulo `3^N`. -/
theorem tower_class (g z N : ℕ) :
    ∃ r < 3 ^ N, ∀ s : ℕ, 3 ^ N ∣ z + 1 + 2 ^ g * s ↔ s % 3 ^ N = r := by
  have : NeZero (3 ^ N) := ⟨by positivity⟩
  have cop : Nat.Coprime (2 ^ g) (3 ^ N) := Nat.Coprime.pow _ _ (by decide)
  have hinv := ZMod.coe_mul_inv_eq_one (2 ^ g) cop
  push_cast at hinv
  set x : ZMod (3 ^ N) := -((z : ZMod (3 ^ N)) + 1) * ((2 : ZMod (3 ^ N)) ^ g)⁻¹ with hx
  refine ⟨x.val, ZMod.val_lt x, fun s => ?_⟩
  rw [← CharP.cast_eq_zero_iff (ZMod (3 ^ N)) (3 ^ N), ← ZMod.val_natCast,
    (ZMod.val_injective _).eq_iff]
  push_cast
  constructor
  · intro h
    rw [hx]
    linear_combination ((2 : ZMod (3 ^ N)) ^ g)⁻¹ * h - (s : ZMod (3 ^ N)) * hinv
  · intro h
    rw [hx] at h
    linear_combination (2 : ZMod (3 ^ N)) ^ g * h - ((z : ZMod (3 ^ N)) + 1) * hinv

/-- **Every given parent has the inverse prefix at every depth.** -/
theorem given_parent_prefix (h B : ℕ) (hh : 1 ≤ h) (hB : 0 < B) :
    ∃ g z : ℕ, g ≤ 6 * h ∧ 0 < z ∧
      shortcutStep^[g] (z + 2 ^ g * ((6 * B - 1) / 3 ^ h)) = 6 * B - 1 := by
  have h3 : 3 ∣ 3 ^ h := dvd_pow_self 3 (by omega)
  have hmod : (6 * B - 1) % 3 ^ h % 3 = 2 := by
    rw [Nat.mod_mod_of_dvd _ h3]; omega
  have xp : 0 < (6 * B - 1) % 3 ^ h := by omega
  obtain ⟨g, z, cap, zp, F⟩ :=
    TriplingSparseUpperReceiver.inverse_prefix h ((6 * B - 1) % 3 ^ h) xp (by omega)
  refine ⟨g, z, cap, zp, ?_⟩
  rw [F]
  exact Nat.mod_add_div _ _

/-- **Given parent: the tower above the canonical prefix node is one class.**
At depth `h` the node `z + 2^g s` with `s = (6B-1)/3^h` has an odd tower of length `N`
(i.e. `3^N ∣ node + 1`) exactly when `s` lies in one residue class modulo `3^N`. -/
theorem given_parent_tower (h B N : ℕ) (hh : 1 ≤ h) (hB : 0 < B) :
    ∃ g z : ℕ, g ≤ 6 * h ∧ 0 < z ∧
      shortcutStep^[g] (z + 2 ^ g * ((6 * B - 1) / 3 ^ h)) = 6 * B - 1 ∧
      ∃ r < 3 ^ N, ∀ s : ℕ, 3 ^ N ∣ z + 1 + 2 ^ g * s ↔ s % 3 ^ N = r := by
  obtain ⟨g, z, cap, zp, F⟩ := given_parent_prefix h B hh hB
  exact ⟨g, z, cap, zp, F, tower_class g z N⟩

end CollatzConjecture.GivenParentTower
