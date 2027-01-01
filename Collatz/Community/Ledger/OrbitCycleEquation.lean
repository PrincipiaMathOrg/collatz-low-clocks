import Mathlib
import Collatz.Community.Ledger.RunUnroll

/-!
# The cycle equation along a periodic orbit

If `3 y + 1 = 2^(e y) f y` for all `y` and `f^[k] x = x`, then with `x_j = f^[j] x`,
`E_j = ∑_(i<j) e(x_i)`, `K = E_k`:
`2^K x = 3^k x + ∑_(j<k) 3^(k-(j+1)) 2^(E_j)` (Böhm–Sontacchi form), obtained from
`RunUnroll.unroll` with `t_j = 1`, `C_j = 1`.
-/

namespace CollatzConjecture.OrbitCycleEquation

open Finset

theorem cycle_eq (f e : ℕ → ℕ) (hstep : ∀ y, 3 * y + 1 = 2 ^ (e y) * f y) {x k : ℕ}
    (hk : f^[k] x = x) :
    2 ^ (∑ j ∈ range k, e (f^[j] x)) * x =
      3 ^ k * x + ∑ j ∈ range k, 3 ^ (k - (j + 1)) * 2 ^ (∑ i ∈ range j, e (f^[i] x)) := by
  have hrec : ∀ j, 2 ^ ((fun j => e (f^[j] x)) j) * (fun j => f^[j] x) (j + 1) =
      3 ^ ((fun _ => 1) j) * (fun j => f^[j] x) j + (fun _ => 1) j := by
    intro j
    simp only [pow_one]
    rw [Function.iterate_succ_apply', ← hstep]
  have h := CollatzConjecture.RunUnroll.unroll (a := fun j => e (f^[j] x)) (t := fun _ => 1)
    (b := fun j => f^[j] x) (C := fun _ => 1) hrec k
  simpa [sum_const, Nat.card_Ico, hk] using h

end CollatzConjecture.OrbitCycleEquation
