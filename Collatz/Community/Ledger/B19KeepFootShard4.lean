import Mathlib
import Collatz.Community.Ledger.B19OccurrenceForms
import Collatz.Community.Ledger.Row314FootData

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 Keep catalogue foot shard 4 (stage 5 draft)

CompanionBook foot books chunk 4 (69 books, 1209 gates) of the 11618-gate Keep catalogue,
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

namespace CollatzConjecture.B19KeepFootShard4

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

/-- Foot shard 4 gates, as ledger Gate lists. -/
def shardGates :=
    Row314FootRank.b2187_1587 ++
    Row314FootRank.b2187_1596 ++
    Row314FootRank.b2187_1638 ++
    Row314FootRank.b2187_1721 ++
    Row314FootRank.b2187_1748 ++
    Row314FootRank.b2187_1750 ++
    Row314FootRank.b2187_1821 ++
    Row314FootRank.b2187_1829 ++
    Row314FootRank.b2187_1833 ++
    Row314FootRank.b2187_1839 ++
    Row314FootRank.b2187_1948 ++
    Row314FootRank.b2187_1961 ++
    Row314FootRank.b2187_2019 ++
    Row314FootRank.b2187_2040 ++
    Row314FootRank.b2187_2058 ++
    Row314FootRank.b2187_2109 ++
    Row314FootRank.b2187_2132 ++
    Row314FootRank.b2187_2160 ++
    Row314FootRank.b2187_2165 ++
    Row314FootRank.b6561_4 ++
    Row314FootRank.b6561_99 ++
    Row314FootRank.b6561_258 ++
    Row314FootRank.b6561_1021 ++
    Row314FootRank.b6561_1047 ++
    Row314FootRank.b6561_1271 ++
    Row314FootRank.b6561_1534 ++
    Row314FootRank.b6561_2018 ++
    Row314FootRank.b6561_2263 ++
    Row314FootRank.b6561_2445 ++
    Row314FootRank.b6561_2747 ++
    Row314FootRank.b6561_2936 ++
    Row314FootRank.b6561_3174 ++
    Row314FootRank.b6561_3234 ++
    Row314FootRank.b6561_3297 ++
    Row314FootRank.b6561_3663 ++
    Row314FootRank.b6561_3944 ++
    Row314FootRank.b6561_3987 ++
    Row314FootRank.b6561_4378 ++
    Row314FootRank.b6561_4450 ++
    Row314FootRank.b6561_4805 ++
    Row314FootRank.b6561_4935 ++
    Row314FootRank.b6561_5283 ++
    Row314FootRank.b6561_5395 ++
    Row314FootRank.b6561_5484 ++
    Row314FootRank.b6561_5850 ++
    Row314FootRank.b6561_6131 ++
    Row314FootRank.b6561_6374 ++
    Row314FootRank.b6561_6392 ++
    Row314FootRank.b81_19 ++
    Row314FootRank.b81_46 ++
    Row314FootRank.b81_73 ++
    Row314FootRank.b243_24 ++
    Row314FootRank.b243_41 ++
    Row314FootRank.b243_65 ++
    Row314FootRank.b243_116 ++
    Row314FootRank.b243_122 ++
    Row314FootRank.b243_146 ++
    Row314FootRank.b243_186 ++
    Row314FootRank.b243_197 ++
    Row314FootRank.b243_203 ++
    Row314FootRank.b243_222 ++
    Row314FootRank.b243_227 ++
    Row314FootRank.b729_5 ++
    Row314FootRank.b729_45 ++
    Row314FootRank.b729_59 ++
    Row314FootRank.b729_72 ++
    Row314FootRank.b729_86 ++
    Row314FootRank.b729_92 ++
    Row314FootRank.b729_98

theorem shardGates_length : shardGates.length = 1209 := by
  decide

/-- Every shard gate fails the Nat gcd test against every
non-survivor founder. -/
theorem shard_all_fail :
    shardGates.all (fun g => foundersNat.all (fun AM =>
      decide (g.form.constant % Nat.gcd AM.2 g.form.slope
        ≠ AM.1 % Nat.gcd AM.2 g.form.slope))) = true := by
  decide

end CollatzConjecture.B19KeepFootShard4
