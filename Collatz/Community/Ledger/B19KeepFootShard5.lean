import Mathlib
import Collatz.Community.Ledger.B19OccurrenceForms
import Collatz.Community.Ledger.Row314FootData

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 Keep catalogue foot shard 5 (stage 5 draft)

CompanionBook foot books chunk 5 (74 books, 1209 gates) of the 11618-gate Keep catalogue,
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

namespace CollatzConjecture.B19KeepFootShard5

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

/-- Foot shard 5 gates, as ledger Gate lists. -/
def shardGates :=
    Row314FootRank.b729_124 ++
    Row314FootRank.b729_155 ++
    Row314FootRank.b729_166 ++
    Row314FootRank.b729_170 ++
    Row314FootRank.b729_173 ++
    Row314FootRank.b729_219 ++
    Row314FootRank.b729_233 ++
    Row314FootRank.b729_248 ++
    Row314FootRank.b729_288 ++
    Row314FootRank.b729_302 ++
    Row314FootRank.b729_315 ++
    Row314FootRank.b729_329 ++
    Row314FootRank.b729_335 ++
    Row314FootRank.b729_341 ++
    Row314FootRank.b729_358 ++
    Row314FootRank.b729_367 ++
    Row314FootRank.b729_398 ++
    Row314FootRank.b729_409 ++
    Row314FootRank.b729_416 ++
    Row314FootRank.b729_462 ++
    Row314FootRank.b729_476 ++
    Row314FootRank.b729_491 ++
    Row314FootRank.b729_531 ++
    Row314FootRank.b729_558 ++
    Row314FootRank.b729_572 ++
    Row314FootRank.b729_578 ++
    Row314FootRank.b729_584 ++
    Row314FootRank.b729_610 ++
    Row314FootRank.b729_641 ++
    Row314FootRank.b729_652 ++
    Row314FootRank.b729_656 ++
    Row314FootRank.b729_659 ++
    Row314FootRank.b729_705 ++
    Row314FootRank.b729_719 ++
    Row314FootRank.b2187_21 ++
    Row314FootRank.b2187_317 ++
    Row314FootRank.b2187_492 ++
    Row314FootRank.b2187_666 ++
    Row314FootRank.b2187_724 ++
    Row314FootRank.b2187_750 ++
    Row314FootRank.b2187_849 ++
    Row314FootRank.b2187_889 ++
    Row314FootRank.b2187_920 ++
    Row314FootRank.b2187_1046 ++
    Row314FootRank.b2187_1395 ++
    Row314FootRank.b2187_1453 ++
    Row314FootRank.b2187_1479 ++
    Row314FootRank.b2187_1578 ++
    Row314FootRank.b2187_1618 ++
    Row314FootRank.b2187_1775 ++
    Row314FootRank.b2187_1950 ++
    Row314FootRank.b2187_2124 ++
    Row314FootRank.b2187_2182 ++
    Row314FootRank.b6561_263 ++
    Row314FootRank.b6561_290 ++
    Row314FootRank.b6561_342 ++
    Row314FootRank.b6561_600 ++
    Row314FootRank.b6561_843 ++
    Row314FootRank.b6561_858 ++
    Row314FootRank.b6561_1100 ++
    Row314FootRank.b6561_1617 ++
    Row314FootRank.b6561_1959 ++
    Row314FootRank.b6561_2367 ++
    Row314FootRank.b6561_2450 ++
    Row314FootRank.b6561_2477 ++
    Row314FootRank.b6561_2529 ++
    Row314FootRank.b6561_2787 ++
    Row314FootRank.b6561_2889 ++
    Row314FootRank.b6561_3045 ++
    Row314FootRank.b6561_3287 ++
    Row314FootRank.b6561_3665 ++
    Row314FootRank.b6561_4637 ++
    Row314FootRank.b6561_4664 ++
    Row314FootRank.b6561_4974

theorem shardGates_length : shardGates.length = 1209 := by
  decide

/-- Every shard gate fails the Nat gcd test against every
non-survivor founder. -/
theorem shard_all_fail :
    shardGates.all (fun g => foundersNat.all (fun AM =>
      decide (g.form.constant % Nat.gcd AM.2 g.form.slope
        ≠ AM.1 % Nat.gcd AM.2 g.form.slope))) = true := by
  decide

end CollatzConjecture.B19KeepFootShard5
