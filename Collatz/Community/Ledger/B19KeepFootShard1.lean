import Mathlib
import Collatz.Community.Ledger.B19OccurrenceForms
import Collatz.Community.Ledger.Row314FootData

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 Keep catalogue foot shard 1 (stage 5 draft)

CompanionBook foot books chunk 1 (63 books, 1200 gates) of the 11618-gate Keep catalogue,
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

namespace CollatzConjecture.B19KeepFootShard1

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

/-- Foot shard 1 gates, as ledger Gate lists. -/
def shardGates :=
    Row314FootRank.b81_37 ++
    Row314FootRank.b81_42 ++
    Row314FootRank.b81_58 ++
    Row314FootRank.b81_68 ++
    Row314FootRank.b81_80 ++
    Row314FootRank.b243_0 ++
    Row314FootRank.b243_1 ++
    Row314FootRank.b243_3 ++
    Row314FootRank.b243_7 ++
    Row314FootRank.b243_10 ++
    Row314FootRank.b243_11 ++
    Row314FootRank.b243_16 ++
    Row314FootRank.b243_23 ++
    Row314FootRank.b243_31 ++
    Row314FootRank.b243_32 ++
    Row314FootRank.b243_33 ++
    Row314FootRank.b243_38 ++
    Row314FootRank.b243_39 ++
    Row314FootRank.b243_43 ++
    Row314FootRank.b243_44 ++
    Row314FootRank.b243_48 ++
    Row314FootRank.b243_62 ++
    Row314FootRank.b243_77 ++
    Row314FootRank.b243_78 ++
    Row314FootRank.b243_81 ++
    Row314FootRank.b243_83 ++
    Row314FootRank.b243_84 ++
    Row314FootRank.b243_88 ++
    Row314FootRank.b243_95 ++
    Row314FootRank.b243_101 ++
    Row314FootRank.b243_104 ++
    Row314FootRank.b243_107 ++
    Row314FootRank.b243_112 ++
    Row314FootRank.b243_113 ++
    Row314FootRank.b243_125 ++
    Row314FootRank.b243_126 ++
    Row314FootRank.b243_131 ++
    Row314FootRank.b243_136 ++
    Row314FootRank.b243_142 ++
    Row314FootRank.b243_147 ++
    Row314FootRank.b243_162 ++
    Row314FootRank.b243_164 ++
    Row314FootRank.b243_167 ++
    Row314FootRank.b243_169 ++
    Row314FootRank.b243_172 ++
    Row314FootRank.b243_178 ++
    Row314FootRank.b243_182 ++
    Row314FootRank.b243_183 ++
    Row314FootRank.b243_185 ++
    Row314FootRank.b243_193 ++
    Row314FootRank.b243_195 ++
    Row314FootRank.b243_200 ++
    Row314FootRank.b243_205 ++
    Row314FootRank.b243_207 ++
    Row314FootRank.b243_210 ++
    Row314FootRank.b243_212 ++
    Row314FootRank.b243_213 ++
    Row314FootRank.b243_223 ++
    Row314FootRank.b243_234 ++
    Row314FootRank.b243_240 ++
    Row314FootRank.b729_2 ++
    Row314FootRank.b729_6 ++
    Row314FootRank.b729_8

theorem shardGates_length : shardGates.length = 1200 := by
  decide

/-- Every shard gate fails the Nat gcd test against every
non-survivor founder. -/
theorem shard_all_fail :
    shardGates.all (fun g => foundersNat.all (fun AM =>
      decide (g.form.constant % Nat.gcd AM.2 g.form.slope
        ≠ AM.1 % Nat.gcd AM.2 g.form.slope))) = true := by
  decide

end CollatzConjecture.B19KeepFootShard1
