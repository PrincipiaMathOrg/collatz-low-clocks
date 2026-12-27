import Mathlib
import Collatz.Community.Ledger.B19OccurrenceForms
import Collatz.Community.Ledger.Row314FootData

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 Keep catalogue foot shard 8 (stage 5 draft)

CompanionBook foot books chunk 8 (65 books, 865 gates) of the 11618-gate Keep catalogue,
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

namespace CollatzConjecture.B19KeepFootShard8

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

/-- Foot shard 8 gates, as ledger Gate lists. -/
def shardGates :=
    Row314FootRank.b59049_45456 ++
    Row314FootRank.b59049_47927 ++
    Row314FootRank.b59049_48413 ++
    Row314FootRank.b59049_49135 ++
    Row314FootRank.b59049_49185 ++
    Row314FootRank.b59049_50600 ++
    Row314FootRank.b59049_52017 ++
    Row314FootRank.b59049_53127 ++
    Row314FootRank.b59049_53397 ++
    Row314FootRank.b59049_54204 ++
    Row314FootRank.b59049_54488 ++
    Row314FootRank.b59049_55696 ++
    Row314FootRank.b59049_56391 ++
    Row314FootRank.b59049_56675 ++
    Row314FootRank.b6561_2003 ++
    Row314FootRank.b6561_2600 ++
    Row314FootRank.b6561_4058 ++
    Row314FootRank.b6561_4787 ++
    Row314FootRank.b6561_6245 ++
    Row314FootRank.b6561_6377 ++
    Row314FootRank.b19683_120 ++
    Row314FootRank.b19683_1221 ++
    Row314FootRank.b19683_2347 ++
    Row314FootRank.b19683_6681 ++
    Row314FootRank.b19683_7782 ++
    Row314FootRank.b19683_8908 ++
    Row314FootRank.b19683_13242 ++
    Row314FootRank.b19683_14343 ++
    Row314FootRank.b19683_15469 ++
    Row314FootRank.b59049_3179 ++
    Row314FootRank.b59049_5366 ++
    Row314FootRank.b59049_9740 ++
    Row314FootRank.b59049_11927 ++
    Row314FootRank.b59049_14600 ++
    Row314FootRank.b59049_22862 ++
    Row314FootRank.b59049_25049 ++
    Row314FootRank.b59049_29423 ++
    Row314FootRank.b59049_31610 ++
    Row314FootRank.b59049_34283 ++
    Row314FootRank.b59049_42545 ++
    Row314FootRank.b59049_44732 ++
    Row314FootRank.b59049_49106 ++
    Row314FootRank.b59049_51293 ++
    Row314FootRank.b59049_53966 ++
    Row314FootRank.b19683_413 ++
    Row314FootRank.b19683_10751 ++
    Row314FootRank.b19683_14993 ++
    Row314FootRank.b59049_1871 ++
    Row314FootRank.b59049_4190 ++
    Row314FootRank.b59049_6974 ++
    Row314FootRank.b59049_8432 ++
    Row314FootRank.b59049_13535 ++
    Row314FootRank.b59049_17312 ++
    Row314FootRank.b59049_21554 ++
    Row314FootRank.b59049_23873 ++
    Row314FootRank.b59049_26657 ++
    Row314FootRank.b59049_28115 ++
    Row314FootRank.b59049_33218 ++
    Row314FootRank.b59049_36995 ++
    Row314FootRank.b59049_41237 ++
    Row314FootRank.b59049_43556 ++
    Row314FootRank.b59049_46340 ++
    Row314FootRank.b59049_47798 ++
    Row314FootRank.b59049_56678 ++
    Row314FootRank.b59049_52901

theorem shardGates_length : shardGates.length = 865 := by
  decide

/-- Every shard gate fails the Nat gcd test against every
non-survivor founder. -/
theorem shard_all_fail :
    shardGates.all (fun g => foundersNat.all (fun AM =>
      decide (g.form.constant % Nat.gcd AM.2 g.form.slope
        ≠ AM.1 % Nat.gcd AM.2 g.form.slope))) = true := by
  decide

end CollatzConjecture.B19KeepFootShard8
