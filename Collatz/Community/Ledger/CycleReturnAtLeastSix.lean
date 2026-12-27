import Mathlib
import Collatz.Community.Ledger.CycleFinsetOrbitBound
import Collatz.Community.Ledger.CycleLengthOne
import Collatz.Community.Ledger.CycleLengthTwo
import Collatz.Community.Ledger.CycleLengthThree
import Collatz.Community.Ledger.CycleLengthFour
import Collatz.Community.Ledger.CycleLengthFive

/-!
# Return times in a nontrivial cycle are at least six

In the finite-set cycle setup (`A` odd, `f` injective `A → A`, `3y+1 = 2^(e y) f y`), any
`x ∈ A` with `1 < x` and `f^[k] x = x`, `k ≥ 1`, has `k ≥ 6`
(by `CycleLengthOne` … `CycleLengthFive`).
-/

namespace CollatzConjecture.CycleReturnAtLeastSix

open CollatzConjecture.CycleFinsetOrbitBound

theorem return_ge_six {A : Finset ℕ} {f e : ℕ → ℕ} (hodd : ∀ x ∈ A, x % 2 = 1)
    (hmap : ∀ x ∈ A, f x ∈ A) (hstep : ∀ y, 3 * y + 1 = 2 ^ (e y) * f y) {x : ℕ}
    (hx : x ∈ A) (hx1 : 1 < x) {k : ℕ} (hk1 : 1 ≤ k) (hk : f^[k] x = x) : 6 ≤ k := by
  by_contra h
  push Not at h
  have mem := orbit_mem hmap hx
  have pos : ∀ n, 1 ≤ f^[n] x := fun n => by have := hodd _ (mem n); omega
  have cp : ∀ n, 1 ≤ e (f^[n] x) := fun n => count_pos hodd hmap (fun y _ => hstep y) (mem n)
  have st : ∀ n, 3 * f^[n] x + 1 = 2 ^ (e (f^[n] x)) * f^[n + 1] x := fun n => by
    rw [Function.iterate_succ_apply']; exact hstep _
  interval_cases k
  · have hk' := hk; simp at hk'
    have := (CollatzConjecture.CycleLengthOne.fixed (x := x) (e := e x)
      (by simpa [hk'] using st 0)).1
    omega
  · have r := CollatzConjecture.CycleLengthTwo.two_cycle (x := x) (y := f x)
      (by simpa using pos 0) (by simpa using pos 1) (by simpa using st 0)
      (by simpa [hk] using st 1)
    omega
  · have r := CollatzConjecture.CycleLengthThree.three_cycle (x := x) (y := f x) (z := f^[2] x)
      (by simpa using pos 0) (by simpa using pos 1) (by simpa using pos 2)
      (by simpa using cp 0) (by simpa using cp 1) (by simpa using cp 2)
      (by simpa using st 0) (by simpa using st 1) (by simpa [hk] using st 2)
    omega
  · have r := CollatzConjecture.CycleLengthFour.four_cycle (x := x) (y := f x) (z := f^[2] x)
      (w := f^[3] x)
      (by simpa using pos 0) (by simpa using pos 1) (by simpa using pos 2)
      (by simpa using pos 3)
      (by simpa using cp 0) (by simpa using cp 1) (by simpa using cp 2) (by simpa using cp 3)
      (by simpa using st 0) (by simpa using st 1) (by simpa using st 2)
      (by simpa [hk] using st 3)
    omega
  · have r := CollatzConjecture.CycleLengthFive.five_cycle (x := x) (y := f x) (z := f^[2] x)
      (w := f^[3] x) (v := f^[4] x)
      (by simpa using pos 0) (by simpa using pos 1) (by simpa using pos 2)
      (by simpa using pos 3) (by simpa using pos 4)
      (by simpa using cp 0) (by simpa using cp 1) (by simpa using cp 2) (by simpa using cp 3)
      (by simpa using cp 4)
      (by simpa using st 0) (by simpa using st 1) (by simpa using st 2)
      (by simpa using st 3) (by simpa [hk] using st 4)
    omega

end CollatzConjecture.CycleReturnAtLeastSix
