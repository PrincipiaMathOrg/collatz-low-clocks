import Mathlib
import Collatz.Community.Ledger.CarryMin

/-!
# Odd counts along a cycle are rotation-invariant

`oddCount_add`: `oddCount (a + b) x = oddCount a x + oddCount b (T^a x)`.
`periodic_shift`: on a periodic point `T^p x = x`, every orbit element `T^i x` is periodic with the
same odd count `K`. Hence `CarryMin.cycle_min` holds for every element of the cycle, in particular
for its least element, and `StrictCarry.cycle_pow` gives `3^K < 2^p` uniformly.
-/

namespace CollatzConjecture.OrbitShift


open CollatzConjecture.SignedPrefixGate

theorem oddCount_add : ∀ a b x : ℕ,
    oddCount (a + b) x = oddCount a x + oddCount b (shortcutStep^[a] x)
  | 0, b, x => by simp [oddCount]
  | a + 1, b, x => by
    rw [show a + 1 + b = (a + b) + 1 by omega, oddCount, oddCount, oddCount_add a b,
      Function.iterate_succ_apply]
    ring

theorem periodic_iter {p x : ℕ} (hx : shortcutStep^[p] x = x) (i : ℕ) :
    shortcutStep^[p] (shortcutStep^[i] x) = shortcutStep^[i] x := by
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hx]

theorem periodic_shift {p x : ℕ} (hx : shortcutStep^[p] x = x) (i : ℕ) :
    oddCount p (shortcutStep^[i] x) = oddCount p x := by
  have h1 := oddCount_add i p x
  have h2 := oddCount_add p i x
  rw [hx] at h2
  rw [add_comm i p] at h1
  omega

theorem cycle_min_all {p x : ℕ} (hx : shortcutStep^[p] x = x) (i : ℕ) :
    3 ^ oddCount p x + 3 ^ oddCount p x * shortcutStep^[i] x ≤
      2 ^ p * shortcutStep^[i] x + 2 ^ oddCount p x := by
  have h := CarryMin.cycle_min (periodic_iter hx i)
  rwa [periodic_shift hx i] at h

end CollatzConjecture.OrbitShift
