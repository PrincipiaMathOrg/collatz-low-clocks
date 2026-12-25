import Mathlib
import Collatz.Community.Ledger.CycleCommonResidue
import Collatz.Community.Ledger.SteepCycleMin

/-!
# No cycle has all odd states in one class modulo a multiple of 4

Completes the parity remark of Rossi n-981bf06d26 §2: if the odd states of a cycle lie in one
class modulo `g` with `4 ∣ g` and some state has halving count `1`, then every halving count is
`1` (`CycleCommonResidue.all_counts_one`), so `S = K`, contradicting `3^K < 2^S`
(`SteepCycleMin.lower`). Hence the gcd `g` of Rossi's note is never divisible by 4 on a cycle.
-/

namespace CollatzConjecture.CycleResidueFour

open Finset

theorem no_cycle_four {A : Finset ℕ} {f e : ℕ → ℕ} {g c : ℤ} {m : ℕ}
    (hA : ∀ x ∈ A, f x ∈ A) (injA : Set.InjOn f A)
    (he : ∀ x ∈ A, 3 * x + 1 = 2 ^ e x * f x)
    (hodd : ∀ x ∈ A, x % 2 = 1)
    (hc : ∀ x ∈ A, g ∣ (x : ℤ) - c) (hm : m ∈ A) (hem : e m = 1) (h4 : (4 : ℤ) ∣ g) :
    False := by
  have h1 := CycleCommonResidue.all_counts_one hA he hodd hc hm hem h4
  have hL := SteepCycleMin.lower hA injA he (fun x hx => by have := hodd x hx; omega) ⟨m, hm⟩
  have hS : ∑ x ∈ A, e x = A.card := by
    rw [sum_congr rfl h1]; simp
  rw [hS] at hL
  have : 2 ^ A.card ≤ 3 ^ A.card := Nat.pow_le_pow_left (by norm_num) _
  omega

end CollatzConjecture.CycleResidueFour
