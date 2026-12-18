import Mathlib
import Collatz.Community.Ledger.B19OccurrenceForms
import Collatz.Community.Ledger.Row314FootData

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 Keep catalogue foot shard 6 (stage 5 draft)

CompanionBook foot books chunk 6 (116 books, 1205 gates) of the 11618-gate Keep catalogue,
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

namespace CollatzConjecture.B19KeepFootShard6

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

/-- Foot shard 6 gates, as ledger Gate lists. -/
def shardGates :=
    Row314FootRank.b6561_5076 ++
    Row314FootRank.b6561_5217 ++
    Row314FootRank.b6561_5232 ++
    Row314FootRank.b6561_5474 ++
    Row314FootRank.b6561_5852 ++
    Row314FootRank.b19683_431 ++
    Row314FootRank.b19683_501 ++
    Row314FootRank.b19683_560 ++
    Row314FootRank.b19683_639 ++
    Row314FootRank.b19683_799 ++
    Row314FootRank.b19683_1028 ++
    Row314FootRank.b19683_1092 ++
    Row314FootRank.b19683_1695 ++
    Row314FootRank.b19683_2243 ++
    Row314FootRank.b19683_2618 ++
    Row314FootRank.b19683_2748 ++
    Row314FootRank.b19683_3208 ++
    Row314FootRank.b19683_3215 ++
    Row314FootRank.b19683_3258 ++
    Row314FootRank.b19683_3279 ++
    Row314FootRank.b19683_3657 ++
    Row314FootRank.b19683_3882 ++
    Row314FootRank.b19683_3903 ++
    Row314FootRank.b19683_4068 ++
    Row314FootRank.b19683_4430 ++
    Row314FootRank.b19683_4875 ++
    Row314FootRank.b19683_5445 ++
    Row314FootRank.b19683_5645 ++
    Row314FootRank.b19683_5908 ++
    Row314FootRank.b19683_6069 ++
    Row314FootRank.b19683_6174 ++
    Row314FootRank.b19683_6255 ++
    Row314FootRank.b19683_6617 ++
    Row314FootRank.b19683_6992 ++
    Row314FootRank.b19683_7062 ++
    Row314FootRank.b19683_7121 ++
    Row314FootRank.b19683_7200 ++
    Row314FootRank.b19683_7360 ++
    Row314FootRank.b19683_7470 ++
    Row314FootRank.b19683_7589 ++
    Row314FootRank.b19683_7653 ++
    Row314FootRank.b19683_8256 ++
    Row314FootRank.b19683_8277 ++
    Row314FootRank.b19683_8804 ++
    Row314FootRank.b19683_9179 ++
    Row314FootRank.b19683_9249 ++
    Row314FootRank.b19683_9309 ++
    Row314FootRank.b19683_9776 ++
    Row314FootRank.b19683_9840 ++
    Row314FootRank.b19683_10218 ++
    Row314FootRank.b19683_10443 ++
    Row314FootRank.b19683_10464 ++
    Row314FootRank.b19683_10629 ++
    Row314FootRank.b19683_10748 ++
    Row314FootRank.b19683_10991 ++
    Row314FootRank.b19683_11436 ++
    Row314FootRank.b19683_12006 ++
    Row314FootRank.b19683_12206 ++
    Row314FootRank.b19683_12469 ++
    Row314FootRank.b19683_12630 ++
    Row314FootRank.b19683_12735 ++
    Row314FootRank.b19683_12816 ++
    Row314FootRank.b19683_13178 ++
    Row314FootRank.b19683_13553 ++
    Row314FootRank.b19683_13623 ++
    Row314FootRank.b19683_13682 ++
    Row314FootRank.b19683_13921 ++
    Row314FootRank.b19683_14150 ++
    Row314FootRank.b19683_14214 ++
    Row314FootRank.b19683_14817 ++
    Row314FootRank.b19683_15365 ++
    Row314FootRank.b19683_15608 ++
    Row314FootRank.b19683_15740 ++
    Row314FootRank.b19683_15810 ++
    Row314FootRank.b19683_15870 ++
    Row314FootRank.b19683_16337 ++
    Row314FootRank.b19683_16380 ++
    Row314FootRank.b19683_16401 ++
    Row314FootRank.b19683_16779 ++
    Row314FootRank.b19683_17004 ++
    Row314FootRank.b19683_17190 ++
    Row314FootRank.b19683_17552 ++
    Row314FootRank.b19683_17795 ++
    Row314FootRank.b19683_17997 ++
    Row314FootRank.b19683_18567 ++
    Row314FootRank.b19683_18767 ++
    Row314FootRank.b19683_19030 ++
    Row314FootRank.b19683_19191 ++
    Row314FootRank.b19683_19212 ++
    Row314FootRank.b19683_19296 ++
    Row314FootRank.b19683_19377 ++
    Row314FootRank.b729_35 ++
    Row314FootRank.b729_60 ++
    Row314FootRank.b729_105 ++
    Row314FootRank.b729_141 ++
    Row314FootRank.b729_278 ++
    Row314FootRank.b729_303 ++
    Row314FootRank.b729_348 ++
    Row314FootRank.b729_384 ++
    Row314FootRank.b729_521 ++
    Row314FootRank.b729_546 ++
    Row314FootRank.b729_591 ++
    Row314FootRank.b729_627 ++
    Row314FootRank.b2187_115 ++
    Row314FootRank.b2187_545 ++
    Row314FootRank.b2187_601 ++
    Row314FootRank.b2187_844 ++
    Row314FootRank.b2187_1142 ++
    Row314FootRank.b2187_1274 ++
    Row314FootRank.b2187_1330 ++
    Row314FootRank.b2187_1573 ++
    Row314FootRank.b2187_2059 ++
    Row314FootRank.b6561_160 ++
    Row314FootRank.b6561_191 ++
    Row314FootRank.b6561_1649 ++
    Row314FootRank.b6561_2307

theorem shardGates_length : shardGates.length = 1205 := by
  decide

/-- Every shard gate fails the Nat gcd test against every
non-survivor founder. -/
theorem shard_all_fail :
    shardGates.all (fun g => foundersNat.all (fun AM =>
      decide (g.form.constant % Nat.gcd AM.2 g.form.slope
        ≠ AM.1 % Nat.gcd AM.2 g.form.slope))) = true := by
  decide

end CollatzConjecture.B19KeepFootShard6
