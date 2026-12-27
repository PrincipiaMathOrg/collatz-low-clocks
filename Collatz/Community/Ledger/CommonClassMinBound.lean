import Mathlib
import Collatz.Community.Ledger.ResidueClassSpread

/-!
# Minimum lower bound from a common residue class and a peak cap

If the `K` states of `A` are pairwise congruent modulo `q > 0`, have minimum `m ∈ A` and
lie below `P < 24 m`, then `(K - 1) q < 23 m` when `m ≥ 1`. With `q = 2g`, `g ≥ 3`
(Rossi n-981bf06d26 §2) this is `m > 6 (K - 1) / 23`: `23 m > 6 (K - 1)`.
-/

namespace CollatzConjecture.CommonClassMinBound

open Finset

theorem spread_lt {A : Finset ℕ} {q m P : ℕ} (hq : 0 < q)
    (hmod : ∀ x ∈ A, x % q = m % q) (hm : m ∈ A) (hlo : ∀ x ∈ A, m ≤ x)
    (hhi : ∀ x ∈ A, x ≤ P) (hm1 : 1 ≤ m) (hcap : P < 24 * m) :
    (A.card - 1) * q < 23 * m := by
  have := ResidueClassSpread.card_spread hq hmod hm hlo hhi
  omega

theorem six_bound {A : Finset ℕ} {g m P : ℕ} (hg : 3 ≤ g)
    (hmod : ∀ x ∈ A, x % (2 * g) = m % (2 * g)) (hm : m ∈ A) (hlo : ∀ x ∈ A, m ≤ x)
    (hhi : ∀ x ∈ A, x ≤ P) (hm1 : 1 ≤ m) (hcap : P < 24 * m) :
    6 * (A.card - 1) < 23 * m := by
  have h := spread_lt (by omega) hmod hm hlo hhi hm1 hcap
  have : (A.card - 1) * 6 ≤ (A.card - 1) * (2 * g) := Nat.mul_le_mul_left _ (by omega)
  linarith

end CollatzConjecture.CommonClassMinBound
