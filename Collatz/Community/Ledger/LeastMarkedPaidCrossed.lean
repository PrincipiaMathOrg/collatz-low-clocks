import Collatz.Community.Ledger.Row314PaidCrossed
import Collatz.Community.Ledger.Row314SeedContraction

/-! # Least marked `PaidCrossed` iff `Merged` (part lean-e92ffc3aa576)

Formalizes the abstract claim asked by @tcejvan19: if `B0 = parent h0` is least
in price among marked buyers, then `Row314PaidCrossed.PaidCrossed W h0` holds
iff `OriginalPaidRayResidual.Merged B0`.

Interfaces (explicit hypotheses, per the part goal):
- `hmin`: `B0` is price-least among marked buyers (`retained old = K` with
  `K = W B0`, and `B0 <= K` in the goal's compressed notation).
- `hmark`: every strictly cheaper buyer `c` with `0 < c` and `c % 9 = 1` is
  marked (the stock condition). This covers the straight and crossed witnesses
  of `Row314CommonRank.Paid`/`Row314PaidCrossed.Crossed` directly, and the
  contracted witness `parent (a + 2^j * (3^o * t))` of
  `Row314SeedContraction.Contracted`, which is `> 0` and `≡ 1 (mod 9)`.
- `hcov`: the `Row314SmallerPaths.Covered` disjunct (which exposes no witness)
  yields some marked strictly cheaper buyer.

Under these, every non-`Merged` disjunct of `PaidCrossed` produces a marked
buyer cheaper than `B0`, contradicting `hmin`; conversely `Merged` is the
first disjunct of `Paid`. -/

namespace CollatzConjecture.LeastMarkedPaidCrossed

open Row314CommonRank (parent)

/-- At a price-least marked buyer, `PaidCrossed` collapses to `Merged`. -/
theorem paidCrossed_iff_merged_of_least_marked
    {W : ℕ → ℕ} {Marked : ℕ → Prop} {B0 h0 : ℕ}
    (hpar : parent h0 = B0)
    (hmin : ∀ c, Marked c → W B0 ≤ W c)
    (hmark : ∀ c, 0 < c → c % 9 = 1 → W c < W B0 → Marked c)
    (hcov : Row314SmallerPaths.Covered h0 → ∃ c, Marked c ∧ W c < W B0) :
    Row314PaidCrossed.PaidCrossed W h0 ↔ OriginalPaidRayResidual.Merged B0 := by
  have hpar' : Row314SeedContraction.parent h0 = B0 := hpar
  constructor
  · intro hpc
    rcases hpc with hpaid | hcross
    · rcases hpaid with hm | hcon | hstr | hpath
      · rwa [hpar] at hm
      · obtain ⟨a, j, k, o, t, hh, lo, hi, price⟩ := hcon
        rw [hpar'] at price
        have hcp : 0 < Row314SeedContraction.parent (a + 2 ^ j * (3 ^ o * t)) := by
          show 0 < 82 + 288 * (a + 2 ^ j * (3 ^ o * t))
          omega
        have hc9 : Row314SeedContraction.parent (a + 2 ^ j * (3 ^ o * t)) % 9 = 1 := by
          show (82 + 288 * (a + 2 ^ j * (3 ^ o * t))) % 9 = 1
          omega
        exact absurd (hmin _ (hmark _ hcp hc9 price)) (not_le.mpr price)
      · obtain ⟨c, cp, cr, lt, left, right⟩ := hstr
        rw [hpar] at lt
        exact absurd (hmin c (hmark c cp cr lt)) (not_le.mpr lt)
      · obtain ⟨c, hc, hlt⟩ := hcov hpath.1
        exact absurd (hmin c hc) (not_le.mpr hlt)
    · obtain ⟨c, cp, cr, lt, left, right⟩ := hcross
      rw [hpar] at lt
      exact absurd (hmin c (hmark c cp cr lt)) (not_le.mpr lt)
  · intro hm
    exact Or.inl (Or.inl (by rw [hpar]; exact hm))

#print axioms paidCrossed_iff_merged_of_least_marked

end CollatzConjecture.LeastMarkedPaidCrossed
