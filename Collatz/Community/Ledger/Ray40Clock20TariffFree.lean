import Collatz.Community.Ledger.Ray40Clock20TariffCore

/-!
# Clock-20 tariff, Free branch (n-e7a5bef5c5)

Split of the iff assembly (part 470 timeouts): Free donor on the three
crossed clock-20 rows is strictly cheaper than the buyer. Explicit
`Nat.mul_le_mul` chain; no nlinarith, no big-coefficient omega.
-/

namespace CollatzConjecture.Ray40Clock20TariffFree
open Ray40IntervalCorePrice (A old buyer_fee)
open Ray40IntervalGeometry (buyer terminal)
open Row314CostedPointed (K)
open TriplingNineStackedThree (Free)
open private buyer_chart_eq buyer_size_lt from Collatz.Community.Ledger.Ray40PricedSelectorFork

set_option exponentiation.threshold 30000
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

/-- Free branch: Free donor is strictly cheaper than the buyer. -/
theorem old_lt_of_free {v w q a C : ℕ} (wp : 0 < w)
    (chart : terminal v = 1 + 4^4215 * w) (hq : q = 3^4215 * w)
    (row : (a = 120145 ∧ C = 182683) ∨ (a = 223709 ∧ C = 340147) ∨
      (a = 422205 ∧ C = 641953))
    (hmod : q % 2^20 = a)
    (hfree : Free (C + 3^13 * (q / 2^20))) :
    old (C + 3^13 * (q / 2^20)) < old (buyer v) := by
  set z := q / 2^20 with hz
  set c := C + 3^13 * z with hc
  have hqform : q = a + 2^20 * z := by
    rw [hz]; exact (Nat.mod_add_div q (2^20)).symm.trans (by rw [hmod])
  have hC2a : C < 2 * a := by
    rcases row with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hc2q : c < 2 * q := by
    rw [hc, hqform]
    have e1 : (3 : ℕ)^13 = 1594323 := by decide
    have e2 : (2 : ℕ)^20 = 1048576 := by decide
    rw [e1, e2, Nat.mul_add, ← Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le hC2a (Nat.mul_le_mul_right z (by decide))
  have hcoeff : 2 * 3^4215 ≤ 152 * (3^4215 + 1) :=
    (Nat.mul_le_mul_right _ (by decide : 2 ≤ 152)).trans
      (Nat.mul_le_mul_left 152 (Nat.le_add_right _ _))
  have hc_le : c ≤ 152 * (3^4215 + 1) * w := by
    refine hc2q.le.trans ?_
    rw [hq, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right w hcoeff
  have buyer_price : old (buyer v) = K * (2^30 * buyer v) := by
    rw [buyer_chart_eq, buyer_fee]
  have hbound : A * c < 2^30 * buyer v := by
    calc
      A * c ≤ A * (152 * (3^4215 + 1) * w) := Nat.mul_le_mul_left A hc_le
      _ = 152 * A * (3^4215 + 1) * w := by ac_rfl
      _ ≤ (2^30 * 5387 * 4^4215) * w :=
        Nat.mul_le_mul_right w Ray40PricedSelectorFork.bound_4215
      _ = 2^30 * (5387 * 4^4215 * w) := by ac_rfl
      _ < 2^30 * buyer v :=
        Nat.mul_lt_mul_of_pos_left (buyer_size_lt chart) (by decide)
  calc
    old c ≤ K * A * c := Ray40Clock20TariffCore.old_le_of_free hfree
    _ = K * (A * c) := by rw [Nat.mul_assoc]
    _ < K * (2^30 * buyer v) :=
      Nat.mul_lt_mul_of_pos_left hbound (Nat.succ_pos _)
    _ = old (buyer v) := buyer_price.symm

#print axioms old_lt_of_free

end CollatzConjecture.Ray40Clock20TariffFree
