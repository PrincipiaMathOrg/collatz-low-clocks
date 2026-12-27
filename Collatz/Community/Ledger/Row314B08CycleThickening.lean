import Collatz.Community.Ledger.Row314B08EarlierPort

namespace CollatzConjecture.Row314B08CycleThickening

open Axis36OddGate (Agree N gate35)
open Axis36ReturnPrice (buyer)
open Row314B08GateFourInterior (BuyerExclusion helpers35)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
set_option autoImplicit false

/-- The positive shortcut cycle has the same constant after two steps
and multiplies the free affine coefficient by three. -/
theorem two_lap (z : ℕ) : shortcutStep^[2] (2 + 4*z) = 2 + 3*z := by
  have h := shortcutIterate_add_pow 2 2 z
  rw [show shortcutStep^[2] 2 = 2 by decide +kernel,
      show shortcutSlope 2 2 = 3 by decide +kernel] at h
  exact h

/-- Use a proved trajectory of one physical port, with a possibly larger
common binary exponent H shared with another port. -/
theorem shift_meets {u h H : ℕ} (hit : shortcutStep^[h] u = 2)
    (bound : h ≤ H) (s : ℕ) :
    ShortcutMeets (u + 4*2^H*s) (u + 3*2^H*s) := by
  have power : (2:ℕ)^H = 2^h * 2^(H-h) := by
    rw [← pow_add, show h + (H-h) = H by omega]
  let z := 2^(H-h)*s
  have step4 : u+4*2^H*s = u+2^h*(4*z) := by
    dsimp [z]; rw [power]; ring
  have step3 : u+3*2^H*s = u+2^h*(3*z) := by
    dsimp [z]; rw [power]; ring
  refine ⟨2+h,h,?_⟩
  rw [Function.iterate_add_apply, step4, step3, shortcutIterate_add_pow,
      shortcutIterate_add_pow, hit]
  rw [show shortcutSlope h u*(4*z) = 4*(shortcutSlope h u*z) by ring, two_lap]
  ring

/-- Literal straight-port return between two original B08 cofactor indices. -/
theorem paths (c H i j k : ℕ) (lo : shortcutStep^[i] (N c) = 2)
    (hi : shortcutStep^[j] (9*N c+2) = 2) (li : i ≤ H) (lj : j ≤ H) :
    Row314B08EarlierPort.Return (c+4*2^H*k) (c+3*2^H*k) := by
  left
  constructor
  · convert shift_meets lo li (1162261467*k) using 1 <;> unfold N <;> ring
  · convert shift_meets hi lj (9*1162261467*k) using 1 <;> unfold N <;> ring

/-- A witnessed pair of ordinary positive trajectories at c gives an
original-price proof on the entire 2^(H+2) neighborhood. -/
theorem original (excluded : BuyerExclusion) (c H i j k : ℕ)
    (lo : shortcutStep^[i] (N c) = 2) (hi : shortcutStep^[j] (9*N c+2) = 2)
    (li : i ≤ H) (lj : j ≤ H)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (buyer (c+4*2^H*k))) :
    Agree P (buyer (c+4*2^H*k)) := by
  by_cases kz : k = 0
  · subst k
    simp only [Nat.mul_zero, Nat.add_zero] at below ⊢
    apply (gate35 inv c (helpers35 excluded c below)).mpr
    exact (show ShortcutMeets (N c) (9*N c+2) from ⟨i,j,lo.trans hi.symm⟩).label inv
  · have pos : 0 < 2^H*k := Nat.mul_pos (by positivity) (by omega)
    have less : c+3*2^H*k < c+4*2^H*k := by
      rw [Nat.mul_assoc 3, Nat.mul_assoc 4]
      omega
    exact Row314B08EarlierPort.original excluded less (paths c H i j k lo hi li lj) inv below

theorem adaptive (excluded : BuyerExclusion) (c i j k : ℕ)
    (lo : shortcutStep^[i] (N c) = 2) (hi : shortcutStep^[j] (9*N c+2) = 2)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (buyer (c+4*2^(max i j)*k))) :
    Agree P (buyer (c+4*2^(max i j)*k)) :=
  original excluded c (max i j) i j k lo hi (le_max_left ..) (le_max_right ..) inv below

#print axioms two_lap
#print axioms shift_meets
#print axioms paths
#print axioms original
#print axioms adaptive
end CollatzConjecture.Row314B08CycleThickening
