import Collatz.Community.Ledger.Ray40Clock20TariffFree
import Collatz.Community.Ledger.Ray40Clock20TariffNonFree

/-!
# Clock-20 tariff iff (n-e7a5bef5c5)

Combiner: for the three crossed clock-20 rows, donor
`c = C + 3^13 * (q / 2^20)`, `q = 3^4215 * w`, `terminal v = 1 + 4^4215 * w`,
`old c < old (buyer v) ↔ Free c`. Phase certificates are in
-/

namespace CollatzConjecture.Ray40Clock20TariffIff
open Ray40IntervalCorePrice (old)
open Ray40IntervalGeometry (buyer terminal)
open TriplingNineStackedThree (Free)

/-- Clock-20 tariff iff on the three crossed rows. -/
theorem old_donor_lt_iff_free {v w q a C : ℕ} (wp : 0 < w)
    (chart : terminal v = 1 + 4^4215 * w) (hq : q = 3^4215 * w)
    (row : (a = 120145 ∧ C = 182683) ∨ (a = 223709 ∧ C = 340147) ∨
      (a = 422205 ∧ C = 641953))
    (hmod : q % 2^20 = a) :
    old (C + 3^13 * (q / 2^20)) < old (buyer v) ↔
      Free (C + 3^13 * (q / 2^20)) :=
  ⟨Ray40Clock20TariffNonFree.free_of_old_lt wp chart hq row hmod,
   Ray40Clock20TariffFree.old_lt_of_free wp chart hq row hmod⟩

theorem row_120145 {v w q : ℕ} (wp : 0 < w)
    (chart : terminal v = 1 + 4^4215 * w) (hq : q = 3^4215 * w)
    (hmod : q % 2^20 = 120145) :
    old (182683 + 3^13 * (q / 2^20)) < old (buyer v) ↔
      Free (182683 + 3^13 * (q / 2^20)) :=
  old_donor_lt_iff_free wp chart hq (Or.inl ⟨rfl, rfl⟩) hmod

theorem row_223709 {v w q : ℕ} (wp : 0 < w)
    (chart : terminal v = 1 + 4^4215 * w) (hq : q = 3^4215 * w)
    (hmod : q % 2^20 = 223709) :
    old (340147 + 3^13 * (q / 2^20)) < old (buyer v) ↔
      Free (340147 + 3^13 * (q / 2^20)) :=
  old_donor_lt_iff_free wp chart hq (Or.inr (Or.inl ⟨rfl, rfl⟩)) hmod

theorem row_422205 {v w q : ℕ} (wp : 0 < w)
    (chart : terminal v = 1 + 4^4215 * w) (hq : q = 3^4215 * w)
    (hmod : q % 2^20 = 422205) :
    old (641953 + 3^13 * (q / 2^20)) < old (buyer v) ↔
      Free (641953 + 3^13 * (q / 2^20)) :=
  old_donor_lt_iff_free wp chart hq (Or.inr (Or.inr ⟨rfl, rfl⟩)) hmod

#print axioms old_donor_lt_iff_free

end CollatzConjecture.Ray40Clock20TariffIff
