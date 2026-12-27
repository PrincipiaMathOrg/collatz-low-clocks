import Mathlib
import Collatz.Community.Ledger.UnequalClockLowerTrace
import Collatz.Community.Ledger.TowerPairChain

/-!
# Absorbed classes are residue classes (n-402bbeffec Lemma 2, "the first t parities fix the path")

`run_mod`: the pair-chain state after `b` steps is unchanged when the first member is moved by
`2^b s` (and the second member by the matching amount). So absorption is a property of the
residue `r = y mod 2^b`, decidable on one representative: `absorbed_class` turns one evaluated
`run b (r, 3r+2, 1, 2)` into the tower jump for every height `h` and every `w` with
`3^(h+1) w - 1 ≡ r (mod 2^b)`. `free_fork` is the `b = 2`, `r = 2` instance
(`3^h w ≡ 1 mod 4`, the known half).
-/

namespace CollatzConjecture.TowerPairClass

open CollatzConjecture.UnequalClockRigidity CollatzConjecture.UnequalClockUpperArm
open CollatzConjecture.TowerPairChain

theorem T_add (z t : ℕ) : ∃ e, T (z + 2 * t) = T z + 3 ^ e * t := by
  have := UnequalClockLowerTrace.shift 1 z t
  simp only [Function.iterate_one, pow_one] at this
  exact ⟨_, this⟩

theorem run_mod (b : ℕ) : ∀ (y z z' s d : ℕ) (c : ℤ), (z : ℤ) = 3 ^ d * y + c →
    (z' : ℤ) = 3 ^ d * ((y + 2 ^ b * s : ℕ) : ℤ) + c →
    (run b (y + 2 ^ b * s, z', d, c)).2.2 = (run b (y, z, d, c)).2.2 := by
  induction b with
  | zero => intro y z z' s d c _ _; rfl
  | succ b ih =>
    intro y z z' s d c hz hz'
    have e2 : y + 2 ^ (b + 1) * s = y + 2 * (2 ^ b * s) := by rw [pow_succ]; ring
    have hp : (y + 2 ^ (b + 1) * s) % 2 = y % 2 := by rw [e2]; omega
    have r1 := step_rel hz
    have r2 := step_rel hz'
    rw [hp] at r2
    obtain ⟨e, he⟩ := T_add y (2 ^ b * s)
    simp only [run]
    rw [hp]
    split_ifs with hsw
    · rw [if_pos hsw] at r1 r2
      have hd : d = 0 := hsw.2.2
      subst hd
      have hzz : z' = z + 2 * (2 ^ b * s) := by
        have : (z' : ℤ) = z + 2 * (2 ^ b * s) := by
          rw [hz', hz, e2]; push_cast; ring
        exact_mod_cast this
      obtain ⟨e', he'⟩ := T_add z (2 ^ b * s)
      rw [hzz, he', show 3 ^ e' * (2 ^ b * s) = 2 ^ b * (3 ^ e' * s) by ring] at r2 ⊢
      exact ih _ _ _ _ _ _ r1 r2
    · rw [if_neg hsw] at r1 r2
      rw [e2, he, show 3 ^ e * (2 ^ b * s) = 2 ^ b * (3 ^ e * s) by ring] at r2 ⊢
      exact ih _ _ _ _ _ _ r1 r2

/-- One evaluated residue certifies a whole class at every height. -/
theorem absorbed_class {b r h w k : ℕ} (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    (hr : (3 ^ (h + 1) * w - 1) % 2 ^ b = r)
    (cert : (run b (r, 3 * r + 2, 1, 2)).2.2 = (0, 0)) :
    shortcutStep^[4 + (h + 2) + b] (39 + 576 * k) =
      shortcutStep^[(h + 1) + b] (2 ^ (h + 1) * w - 1) ∧
    0 < 2 ^ (h + 1) * w - 1 ∧ 2 ^ (h + 1) * w - 1 < 39 + 576 * k := by
  apply tower_jump hw hv
  have hP : 1 ≤ 3 ^ (h + 1) * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e3 : 3 ^ (h + 2) * w = 3 * (3 ^ (h + 1) * w) := by rw [pow_succ]; ring
  have hy : 3 ^ (h + 1) * w - 1 = r + 2 ^ b * ((3 ^ (h + 1) * w - 1) / 2 ^ b) := by
    rw [← hr]; exact (Nat.mod_add_div _ _).symm
  have hz : ((3 ^ (h + 2) * w - 1 : ℕ) : ℤ) =
      3 ^ 1 * ((r + 2 ^ b * ((3 ^ (h + 1) * w - 1) / 2 ^ b) : ℕ) : ℤ) + 2 := by
    rw [← hy, e3]
    push_cast [Nat.cast_sub hP, Nat.cast_sub (by omega : 1 ≤ 3 * (3 ^ (h + 1) * w))]
    ring
  have key := run_mod b r (3 * r + 2) _ ((3 ^ (h + 1) * w - 1) / 2 ^ b) 1 2
    (by push_cast; ring) hz
  rw [← hy] at key
  rw [key, cert]

/-- The free fork: `3^(h+1) w - 1 ≡ 2 (mod 4)` (that is, `3^h w ≡ 1 mod 4`) is absorbed in two
steps, at every height. -/
theorem free_fork {h w k : ℕ} (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    (hr : (3 ^ (h + 1) * w - 1) % 4 = 2) :
    shortcutStep^[4 + (h + 2) + 2] (39 + 576 * k) =
      shortcutStep^[(h + 1) + 2] (2 ^ (h + 1) * w - 1) ∧
    0 < 2 ^ (h + 1) * w - 1 ∧ 2 ^ (h + 1) * w - 1 < 39 + 576 * k :=
  absorbed_class (b := 2) (r := 2) hw hv (by rw [show (2 : ℕ) ^ 2 = 4 by norm_num]; exact hr) (by decide)

end CollatzConjecture.TowerPairClass
