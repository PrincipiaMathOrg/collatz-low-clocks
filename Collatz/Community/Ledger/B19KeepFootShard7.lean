import Mathlib
import Collatz.Community.Ledger.B19OccurrenceForms
import Collatz.Community.Ledger.Row314FootData

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 Keep catalogue foot shard 7 (stage 5 draft)

CompanionBook foot books chunk 7 (94 books, 1201 gates) of the 11618-gate Keep catalogue,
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

namespace CollatzConjecture.B19KeepFootShard7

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

/-- Foot shard 7 gates, as ledger Gate lists. -/
def shardGates :=
    Row314FootRank.b6561_2378 ++
    Row314FootRank.b6561_3408 ++
    Row314FootRank.b6561_3836 ++
    Row314FootRank.b6561_4494 ++
    Row314FootRank.b6561_4534 ++
    Row314FootRank.b6561_4565 ++
    Row314FootRank.b6561_5595 ++
    Row314FootRank.b6561_6023 ++
    Row314FootRank.b19683_180 ++
    Row314FootRank.b19683_702 ++
    Row314FootRank.b19683_992 ++
    Row314FootRank.b19683_1478 ++
    Row314FootRank.b19683_3030 ++
    Row314FootRank.b19683_3804 ++
    Row314FootRank.b19683_4146 ++
    Row314FootRank.b19683_4554 ++
    Row314FootRank.b19683_4716 ++
    Row314FootRank.b19683_5991 ++
    Row314FootRank.b19683_6333 ++
    Row314FootRank.b19683_6741 ++
    Row314FootRank.b19683_7263 ++
    Row314FootRank.b19683_7553 ++
    Row314FootRank.b19683_8039 ++
    Row314FootRank.b19683_9591 ++
    Row314FootRank.b19683_10365 ++
    Row314FootRank.b19683_10707 ++
    Row314FootRank.b19683_11115 ++
    Row314FootRank.b19683_11277 ++
    Row314FootRank.b19683_12552 ++
    Row314FootRank.b19683_12894 ++
    Row314FootRank.b19683_13302 ++
    Row314FootRank.b19683_13824 ++
    Row314FootRank.b19683_14114 ++
    Row314FootRank.b19683_16152 ++
    Row314FootRank.b19683_16301 ++
    Row314FootRank.b19683_16926 ++
    Row314FootRank.b19683_17268 ++
    Row314FootRank.b19683_17676 ++
    Row314FootRank.b19683_17838 ++
    Row314FootRank.b19683_18488 ++
    Row314FootRank.b19683_19113 ++
    Row314FootRank.b19683_19455 ++
    Row314FootRank.b59049_56 ++
    Row314FootRank.b59049_909 ++
    Row314FootRank.b59049_1716 ++
    Row314FootRank.b59049_2000 ++
    Row314FootRank.b59049_2486 ++
    Row314FootRank.b59049_2688 ++
    Row314FootRank.b59049_4187 ++
    Row314FootRank.b59049_4673 ++
    Row314FootRank.b59049_6090 ++
    Row314FootRank.b59049_8561 ++
    Row314FootRank.b59049_9047 ++
    Row314FootRank.b59049_9769 ++
    Row314FootRank.b59049_9819 ++
    Row314FootRank.b59049_11234 ++
    Row314FootRank.b59049_12651 ++
    Row314FootRank.b59049_13761 ++
    Row314FootRank.b59049_14031 ++
    Row314FootRank.b59049_14838 ++
    Row314FootRank.b59049_15122 ++
    Row314FootRank.b59049_16330 ++
    Row314FootRank.b59049_17025 ++
    Row314FootRank.b59049_17309 ++
    Row314FootRank.b59049_19739 ++
    Row314FootRank.b59049_20592 ++
    Row314FootRank.b59049_21399 ++
    Row314FootRank.b59049_21683 ++
    Row314FootRank.b59049_22169 ++
    Row314FootRank.b59049_22371 ++
    Row314FootRank.b59049_23870 ++
    Row314FootRank.b59049_24356 ++
    Row314FootRank.b59049_25773 ++
    Row314FootRank.b59049_28244 ++
    Row314FootRank.b59049_28730 ++
    Row314FootRank.b59049_29452 ++
    Row314FootRank.b59049_29502 ++
    Row314FootRank.b59049_30917 ++
    Row314FootRank.b59049_32334 ++
    Row314FootRank.b59049_33444 ++
    Row314FootRank.b59049_33714 ++
    Row314FootRank.b59049_34521 ++
    Row314FootRank.b59049_34805 ++
    Row314FootRank.b59049_36013 ++
    Row314FootRank.b59049_36708 ++
    Row314FootRank.b59049_36992 ++
    Row314FootRank.b59049_39422 ++
    Row314FootRank.b59049_40275 ++
    Row314FootRank.b59049_41082 ++
    Row314FootRank.b59049_41366 ++
    Row314FootRank.b59049_41852 ++
    Row314FootRank.b59049_42054 ++
    Row314FootRank.b59049_43553 ++
    Row314FootRank.b59049_44039

theorem shardGates_length : shardGates.length = 1201 := by
  decide

/-- Every shard gate fails the Nat gcd test against every
non-survivor founder. -/
theorem shard_all_fail :
    shardGates.all (fun g => foundersNat.all (fun AM =>
      decide (g.form.constant % Nat.gcd AM.2 g.form.slope
        ≠ AM.1 % Nat.gcd AM.2 g.form.slope))) = true := by
  decide

end CollatzConjecture.B19KeepFootShard7
