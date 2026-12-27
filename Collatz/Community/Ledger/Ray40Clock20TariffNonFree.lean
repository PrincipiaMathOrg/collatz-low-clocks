import Collatz.Community.Ledger.Ray40Clock20TariffCore
import Collatz.Community.Ledger.Ray40Depth8430FeeBoundary

/-!
# Clock-20 tariff, non-Free branch (n-e7a5bef5c5)

Split of the iff assembly (part 470 timeouts): a strictly cheaper donor
on the three crossed clock-20 rows must be Free. The slope contradiction
is explicit `Nat.add_le_add` arithmetic; no big-coefficient omega.
-/

namespace CollatzConjecture.Ray40Clock20TariffNonFree
open Ray40IntervalCorePrice (A old)
open Ray40IntervalGeometry (buyer terminal)
open Row314CostedPointed (K)
open TriplingNineStackedThree (Free Bottom)

set_option exponentiation.threshold 30000
set_option maxRecDepth 50000
set_option maxHeartbeats 60000000

/-- Non-Free branch: cheaper donor must be Free. -/
theorem free_of_old_lt {v w q a C : ℕ} (wp : 0 < w)
    (chart : terminal v = 1 + 4^4215 * w) (hq : q = 3^4215 * w)
    (row : (a = 120145 ∧ C = 182683) ∨ (a = 223709 ∧ C = 340147) ∨
      (a = 422205 ∧ C = 641953))
    (hmod : q % 2^20 = a)
    (cheap : old (C + 3^13 * (q / 2^20)) < old (buyer v)) :
    Free (C + 3^13 * (q / 2^20)) := by
  by_contra hfree
  set z := q / 2^20 with hz
  set c := C + 3^13 * z with hc
  have hqform : q = a + 2^20 * z := by
    rw [hz]; exact (Nat.mod_add_div q (2^20)).symm.trans (by rw [hmod])
  have off : ¬ Bottom c := fun hb =>
    hfree (Ray40Clock20TariffCore.bottom_subset_free hb)
  have charged : old c = K * 152 * A * c :=
    Ray40OffRowTariff.charged_formula off hfree
  have slope := Ray40Depth8430FeeBoundary.charged_slope_4215 wp chart charged cheap
  rw [← hq, hc, hqform] at slope
  have e1 : (3 : ℕ)^13 = 1594323 := by decide
  have e2 : (2 : ℕ)^20 = 1048576 := by decide
  rw [e1, e2, Nat.mul_add, Nat.mul_add] at slope
  rcases row with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd slope (not_lt.mpr (Nat.add_le_add (by decide)
      (by rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right z (by decide))))
  · exact absurd slope (not_lt.mpr (Nat.add_le_add (by decide)
      (by rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right z (by decide))))
  · exact absurd slope (not_lt.mpr (Nat.add_le_add (by decide)
      (by rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right z (by decide))))

#print axioms free_of_old_lt

end CollatzConjecture.Ray40Clock20TariffNonFree
