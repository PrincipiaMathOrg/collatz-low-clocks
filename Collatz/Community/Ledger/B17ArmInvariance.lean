import Mathlib
import Collatz.Community.Ledger.B17ArmGlue

/-! B17 arm matching step 9 (delegate lean-514db225444d, lean-h).
Invariance lemmas for transporting `identPath` step conditions
from `t = 0` to general `t`: a path-node coordinate affine in
`t` with slope divisible by 3 keeps its residue mod 3 (hence
the forced `f` parity and `u % 3 != 0`), and the parity
condition converts to the `PathOk` form
`f % 2 = if u % 3 = 2 then 0 else 1`.

Guards: the affine forms of intermediate path nodes are NOT
proved here; c1 <= 3 is not established until instantiation. -/

namespace B17ArmMatching

theorem mod3_affine (u0 s t : Nat) :
    (u0 + 3 * s * t) % 3 = u0 % 3 := by
  rw [show 3 * s * t = 3 * (s * t) by ring,
    Nat.add_mul_mod_self_left]

theorem parity_form {u f : Nat} (hmod : u % 3 ≠ 0)
    (hpar : f % 2 = 0 ↔ u % 3 = 2) :
    f % 2 = if u % 3 = 2 then 0 else 1 := by
  have hf : f % 2 < 2 := Nat.mod_lt f (by norm_num)
  have hu : u % 3 < 3 := Nat.mod_lt u (by norm_num)
  by_cases h2 : u % 3 = 2
  · rw [if_pos h2]
    exact hpar.mpr h2
  · rw [if_neg h2]
    omega

theorem exact_child_affine {u0 s t f : Nat}
    (hexact : 3 * ((u0 * 2 ^ (f + 1) - 1) / 3) + 1
      = u0 * 2 ^ (f + 1)) :
    3 * (((u0 + 3 * s * t) * 2 ^ (f + 1) - 1) / 3) + 1
      = (u0 + 3 * s * t) * 2 ^ (f + 1)
    ∧ ((u0 + 3 * s * t) * 2 ^ (f + 1) - 1) / 3
      = (u0 * 2 ^ (f + 1) - 1) / 3 + s * t * 2 ^ (f + 1) := by
  have h := B17StrataBackward.back_step_affine
    (u0 := u0) (s := s) (t := t) (f := f) (hexact.trans (mul_comm _ _))
  have hexp : (u0 + 3 * s * t) * 2 ^ (f + 1)
      = u0 * 2 ^ (f + 1) + 3 * (2 ^ (f + 1) * s * t) := by ring
  constructor
  · omega
  · rw [h]; ring

end B17ArmMatching
