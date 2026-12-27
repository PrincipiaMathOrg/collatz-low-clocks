import Mathlib
import Collatz.Community.Ledger.CycleFinsetOrbitBound

/-!
# A periodic orbit through `x > 1` never visits `1`

In the finite-set cycle setup (`A` odd, `f` maps `A` into `A`, `3y+1 = 2^(e y) f y`):
`1 ∈ A` forces `f 1 = 1`; hence if `x ∈ A`, `1 < x` and `f^[k] x = x` with `k ≥ 1`, then every
`f^[n] x > 1`.
-/

namespace CollatzConjecture.CycleAvoidsOne

open CollatzConjecture.CycleFinsetOrbitBound

theorem f_one {A : Finset ℕ} {f e : ℕ → ℕ} (hodd : ∀ x ∈ A, x % 2 = 1)
    (hmap : ∀ x ∈ A, f x ∈ A) (hstep : ∀ y, 3 * y + 1 = 2 ^ (e y) * f y) (h1 : 1 ∈ A) :
    f 1 = 1 := by
  have h := hstep 1
  have ho := hodd (f 1) (hmap 1 h1)
  have hp : 1 ≤ 2 ^ (e 1) := Nat.one_le_two_pow
  have hle : f 1 ≤ 4 := by
    have : f 1 ≤ 2 ^ (e 1) * f 1 := Nat.le_mul_of_pos_left _ hp
    omega
  interval_cases hf : f 1
  · omega
  · rfl
  · omega
  · -- f 1 = 3: 4 = 2^e * 3 impossible
    exfalso
    have : 3 ∣ 4 := ⟨2 ^ (e 1), by rw [mul_comm]; omega⟩
    omega
  · omega

theorem orbit_gt_one {A : Finset ℕ} {f e : ℕ → ℕ} (hodd : ∀ x ∈ A, x % 2 = 1)
    (hmap : ∀ x ∈ A, f x ∈ A) (hstep : ∀ y, 3 * y + 1 = 2 ^ (e y) * f y) {x : ℕ}
    (hx : x ∈ A) (hx1 : 1 < x) {k : ℕ} (hk1 : 1 ≤ k) (hk : f^[k] x = x) :
    ∀ n, 1 < f^[n] x := by
  intro n
  by_contra hc
  push Not at hc
  have mem := orbit_mem hmap hx
  have hpos := hodd _ (mem n)
  have hn1 : f^[n] x = 1 := by omega
  have h1A : 1 ∈ A := hn1 ▸ mem n
  have hf1 := f_one hodd hmap hstep h1A
  have hfix : ∀ m, f^[m] 1 = 1 := fun m => Function.iterate_fixed hf1 m
  have hkn : f^[k * n] x = x := Function.iterate_mul f k n ▸ Function.iterate_fixed hk n
  have hge : n ≤ k * n := Nat.le_mul_of_pos_left n hk1
  have : f^[k * n] x = 1 := by
    rw [show k * n = (k * n - n) + n by omega, Function.iterate_add_apply, hn1, hfix]
  omega

end CollatzConjecture.CycleAvoidsOne
