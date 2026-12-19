import Mathlib
import Collatz.Community.Ledger.B19OccurrenceForms
import Collatz.Community.Ledger.Row314FootData

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 Keep catalogue foot shard 3 (stage 5 draft)

CompanionBook foot books chunk 3 (73 books, 1213 gates) of the 11618-gate Keep catalogue,
imported directly from `Row314FootData` so the gate data
is the ledger data, not a Python extraction. For each of
the ten non-survivor founders (stage 4
`nonSurvivorFounders`, here as Nat pairs), every gate in
the shard fails the gcd test, checked by `decide` on the
Nat form `c % gcd M d != A % gcd M d`, with a bridge to
the Int dvd form used by `catalogue_no_hit`.

Not proved: remaining foot books, low/joint/small/image
catalogue components, catalogue completeness as a Keep
superset, occurrence completeness, exclusion, MarkedRows
i=18.
-/

namespace CollatzConjecture.B19KeepFootShard3

open CollatzConjecture.B19OccurrenceForms

/-- Nat bridge: unequal residues mod `Nat.gcd M d` imply
the Int gcd does not divide `c - A`. -/
theorem not_dvd_of_nat_mod_ne {A M c d : ℕ}
    (h : c % Nat.gcd M d ≠ A % Nat.gcd M d) :
    ¬ (Int.gcd (M : ℤ) (d : ℤ) : ℤ) ∣ (c : ℤ) - A := by
  intro hdvd
  apply h
  have hg : Int.gcd (M : ℤ) (d : ℤ) = Nat.gcd M d := by
    simp [Int.gcd]
  rw [hg] at hdvd
  have hmod : (c : ℤ) % (Nat.gcd M d : ℤ)
      = (A : ℤ) % (Nat.gcd M d : ℤ) := by
    have hme : (c : ℤ) ≡ (A : ℤ)
        [ZMOD (Nat.gcd M d : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have hneg : (Nat.gcd M d : ℤ) ∣ (A : ℤ) - c := by
        have := dvd_neg.mpr hdvd
        rwa [neg_sub] at this
      exact hneg
    exact hme
  omega

def foundersNat : List (ℕ × ℕ) :=
  [(1862122546, 2293235712),
    (2156762674, 146767085568),
    (165573144370, 220150628352),
    (35359476274, 55037657088),
    (4889883991474, 21134460321792),
    (10314107873074, 10567230160896),
    (4254517810, 18345885696),
    (5235984946, 6115295232),
    (597281236786, 1174136684544),
    (100305042994, 165112971264)]

theorem foundersNat_length : foundersNat.length = 10 := rfl

/-- Foot shard 3 gates, as ledger Gate lists. -/
def shardGates :=
    Row314FootRank.b729_556 ++
    Row314FootRank.b729_557 ++
    Row314FootRank.b729_562 ++
    Row314FootRank.b729_571 ++
    Row314FootRank.b729_577 ++
    Row314FootRank.b729_579 ++
    Row314FootRank.b729_596 ++
    Row314FootRank.b729_597 ++
    Row314FootRank.b729_606 ++
    Row314FootRank.b729_614 ++
    Row314FootRank.b729_615 ++
    Row314FootRank.b729_618 ++
    Row314FootRank.b729_621 ++
    Row314FootRank.b729_624 ++
    Row314FootRank.b729_626 ++
    Row314FootRank.b729_629 ++
    Row314FootRank.b729_637 ++
    Row314FootRank.b729_638 ++
    Row314FootRank.b729_642 ++
    Row314FootRank.b729_649 ++
    Row314FootRank.b729_654 ++
    Row314FootRank.b729_662 ++
    Row314FootRank.b729_663 ++
    Row314FootRank.b729_665 ++
    Row314FootRank.b729_677 ++
    Row314FootRank.b729_678 ++
    Row314FootRank.b729_682 ++
    Row314FootRank.b729_695 ++
    Row314FootRank.b729_718 ++
    Row314FootRank.b729_723 ++
    Row314FootRank.b729_727 ++
    Row314FootRank.b2187_12 ++
    Row314FootRank.b2187_18 ++
    Row314FootRank.b2187_20 ++
    Row314FootRank.b2187_114 ++
    Row314FootRank.b2187_129 ++
    Row314FootRank.b2187_159 ++
    Row314FootRank.b2187_237 ++
    Row314FootRank.b2187_247 ++
    Row314FootRank.b2187_363 ++
    Row314FootRank.b2187_371 ++
    Row314FootRank.b2187_375 ++
    Row314FootRank.b2187_381 ++
    Row314FootRank.b2187_490 ++
    Row314FootRank.b2187_503 ++
    Row314FootRank.b2187_533 ++
    Row314FootRank.b2187_582 ++
    Row314FootRank.b2187_651 ++
    Row314FootRank.b2187_674 ++
    Row314FootRank.b2187_707 ++
    Row314FootRank.b2187_733 ++
    Row314FootRank.b2187_747 ++
    Row314FootRank.b2187_867 ++
    Row314FootRank.b2187_888 ++
    Row314FootRank.b2187_966 ++
    Row314FootRank.b2187_1019 ++
    Row314FootRank.b2187_1101 ++
    Row314FootRank.b2187_1104 ++
    Row314FootRank.b2187_1152 ++
    Row314FootRank.b2187_1193 ++
    Row314FootRank.b2187_1219 ++
    Row314FootRank.b2187_1235 ++
    Row314FootRank.b2187_1262 ++
    Row314FootRank.b2187_1311 ++
    Row314FootRank.b2187_1403 ++
    Row314FootRank.b2187_1431 ++
    Row314FootRank.b2187_1436 ++
    Row314FootRank.b2187_1473 ++
    Row314FootRank.b2187_1507 ++
    Row314FootRank.b2187_1514 ++
    Row314FootRank.b2187_1528 ++
    Row314FootRank.b2187_1549 ++
    Row314FootRank.b2187_1557

theorem shardGates_length : shardGates.length = 1213 := by
  decide

/-- Every shard gate fails the Nat gcd test against every
non-survivor founder. -/
theorem shard_all_fail :
    shardGates.all (fun g => foundersNat.all (fun AM =>
      decide (g.form.constant % Nat.gcd AM.2 g.form.slope
        ≠ AM.1 % Nat.gcd AM.2 g.form.slope))) = true := by
  decide

end CollatzConjecture.B19KeepFootShard3
