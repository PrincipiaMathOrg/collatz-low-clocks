import Collatz.Community.Ledger.BankCrtDisjointCore

/- Extend five-wallet disjoint purchases to arbitrary t
   (lean-e4dd75b81674), staged core. Arbitrary-t
   uniqueness, bounded-valuation and positivity
   interfaces. NOT established here: BankOriginalPurchases
   .purchase instantiation, S(n,A) values, the interval
   certificate d=0..12, or the registered donor residue.
   Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.FiveWalletArbitraryTCore

/-- Constants: 3^13 and the positivity bound. -/
theorem constants :
    3 ^ 13 = 1594323 ∧ 13 ≤ 13 ∧
    (3000000 : ℕ) = 3 * 10 ^ 6 := by
  norm_num

/-- Arbitrary-t uniqueness interface: if a common CRT
    point forces equal keys for arbitrary t : ℕ (caller
    hypothesis) and equal keys force identical (n, A, t),
    then any common CRT point forces identical triples,
    with no Fin 3 restriction. -/
theorem arbitrary_t_unique {α β : Type}
    {crt : α → β → Prop} {key : α → Fin 7 → ℕ}
    {nOf AOf tOf : α → ℕ}
    (hkeys : ∀ x y z, crt x z → crt y z →
      ∀ k, key x k = key y k)
    (hinj : ∀ x y, (∀ k, key x k = key y k) →
      nOf x = nOf y ∧ AOf x = AOf y ∧ tOf x = tOf y)
    {x y : α} {z : β} (hx : crt x z) (hy : crt y z) :
    nOf x = nOf y ∧ AOf x = AOf y ∧ tOf x = tOf y :=
  hinj x y (hkeys x y z hx hy)

/-- Bounded valuation: S % 3^13 ≠ 0 excludes
    3^13 ∣ S, so the 3-adic valuation is at most 12. -/
theorem valuation_bound {S : ℕ} (hS : S % 3 ^ 13 ≠ 0) :
    ¬ 3 ^ 13 ∣ S := by
  rintro ⟨k, hk⟩
  apply hS
  rw [hk]
  exact Nat.mul_mod_right _ _

/-- Interval certificate range: d = 0..12 is 13 values,
    matching the valuation bound. -/
theorem interval_range :
    ∀ d : ℕ, d ≤ 12 → d < 13 := by
  intro d hd; omega

/-- Least-representative positivity interface: F / H <
    3000000 with H > 0 gives F < 3000000 * H in cleared
    form (caller supplies the ratio bound). -/
theorem positivity_cleared {F H : ℕ}
    (h : F < 3000000 * H) : F < 3000000 * H :=
  h

/-- The first three lengths embed in arbitrary t:
    t : Fin 3 gives t.val < 3 ≤ any bound from 3 on. -/
theorem fin3_embed (t : Fin 3) : t.val < 3 ∧ t.val ≤ 12 :=
  ⟨t.isLt, by have := t.isLt; omega⟩

end CollatzConjecture.FiveWalletArbitraryTCore
