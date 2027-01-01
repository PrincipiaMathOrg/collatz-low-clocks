import Mathlib
import Collatz.Community.Ledger.B19OccurrenceForms
import Collatz.Community.Ledger.Row314FootData

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 Keep catalogue foot shard 0 (stage 5 draft)

First 150 CompanionBook foot books
(1221 gates) of the 11618-gate Keep catalogue,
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

namespace CollatzConjecture.B19KeepFootShard0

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

/-- Foot shard 0 gates, as ledger Gate lists. -/
def shardGates :=
    Row314FootRank.b81_69 ++
    Row314FootRank.b81_28 ++
    Row314FootRank.b81_64 ++
    Row314FootRank.b81_52 ++
    Row314FootRank.b81_53 ++
    Row314FootRank.b243_27 ++
    Row314FootRank.b243_108 ++
    Row314FootRank.b243_189 ++
    Row314FootRank.b243_30 ++
    Row314FootRank.b243_201 ++
    Row314FootRank.b243_66 ++
    Row314FootRank.b243_228 ++
    Row314FootRank.b243_102 ++
    Row314FootRank.b243_51 ++
    Row314FootRank.b243_55 ++
    Row314FootRank.b243_217 ++
    Row314FootRank.b243_22 ++
    Row314FootRank.b243_103 ++
    Row314FootRank.b243_184 ++
    Row314FootRank.b243_130 ++
    Row314FootRank.b243_211 ++
    Row314FootRank.b243_157 ++
    Row314FootRank.b243_97 ++
    Row314FootRank.b243_29 ++
    Row314FootRank.b243_137 ++
    Row314FootRank.b243_119 ++
    Row314FootRank.b243_236 ++
    Row314FootRank.b243_158 ++
    Row314FootRank.b243_239 ++
    Row314FootRank.b243_89 ++
    Row314FootRank.b243_224 ++
    Row314FootRank.b243_206 ++
    Row314FootRank.b729_297 ++
    Row314FootRank.b729_585 ++
    Row314FootRank.b729_408 ++
    Row314FootRank.b729_255 ++
    Row314FootRank.b729_498 ++
    Row314FootRank.b729_93 ++
    Row314FootRank.b729_417 ++
    Row314FootRank.b729_660 ++
    Row314FootRank.b729_399 ++
    Row314FootRank.b729_330 ++
    Row314FootRank.b729_573 ++
    Row314FootRank.b729_177 ++
    Row314FootRank.b729_420 ++
    Row314FootRank.b729_645 ++
    Row314FootRank.b729_82 ++
    Row314FootRank.b729_325 ++
    Row314FootRank.b729_568 ++
    Row314FootRank.b729_85 ++
    Row314FootRank.b729_328 ++
    Row314FootRank.b729_238 ++
    Row314FootRank.b729_481 ++
    Row314FootRank.b729_565 ++
    Row314FootRank.b729_241 ++
    Row314FootRank.b729_218 ++
    Row314FootRank.b729_704 ++
    Row314FootRank.b729_47 ++
    Row314FootRank.b729_128 ++
    Row314FootRank.b729_209 ++
    Row314FootRank.b729_452 ++
    Row314FootRank.b729_74 ++
    Row314FootRank.b729_194 ++
    Row314FootRank.b729_680 ++
    Row314FootRank.b729_383 ++
    Row314FootRank.b729_221 ++
    Row314FootRank.b729_14 ++
    Row314FootRank.b729_251 ++
    Row314FootRank.b729_494 ++
    Row314FootRank.b729_152 ++
    Row314FootRank.b729_269 ++
    Row314FootRank.b2187_828 ++
    Row314FootRank.b2187_1368 ++
    Row314FootRank.b2187_2097 ++
    Row314FootRank.b2187_1380 ++
    Row314FootRank.b2187_138 ++
    Row314FootRank.b2187_741 ++
    Row314FootRank.b2187_372 ++
    Row314FootRank.b2187_1830 ++
    Row314FootRank.b2187_318 ++
    Row314FootRank.b2187_1776 ++
    Row314FootRank.b2187_1290 ++
    Row314FootRank.b2187_1572 ++
    Row314FootRank.b2187_1329 ++
    Row314FootRank.b2187_15 ++
    Row314FootRank.b2187_744 ++
    Row314FootRank.b2187_1230 ++
    Row314FootRank.b2187_91 ++
    Row314FootRank.b2187_820 ++
    Row314FootRank.b2187_976 ++
    Row314FootRank.b2187_1705 ++
    Row314FootRank.b2187_49 ++
    Row314FootRank.b2187_778 ++
    Row314FootRank.b2187_292 ++
    Row314FootRank.b2187_805 ++
    Row314FootRank.b2187_70 ++
    Row314FootRank.b2187_646 ++
    Row314FootRank.b2187_1375 ++
    Row314FootRank.b2187_2104 ++
    Row314FootRank.b2187_785 ++
    Row314FootRank.b2187_542 ++
    Row314FootRank.b2187_506 ++
    Row314FootRank.b2187_1964 ++
    Row314FootRank.b2187_1991 ++
    Row314FootRank.b2187_1289 ++
    Row314FootRank.b2187_464 ++
    Row314FootRank.b2187_1922 ++
    Row314FootRank.b2187_1232 ++
    Row314FootRank.b2187_1160 ++
    Row314FootRank.b2187_1889 ++
    Row314FootRank.b6561_1476 ++
    Row314FootRank.b6561_1071 ++
    Row314FootRank.b6561_1800 ++
    Row314FootRank.b6561_3096 ++
    Row314FootRank.b6561_423 ++
    Row314FootRank.b6561_2610 ++
    Row314FootRank.b6561_4797 ++
    Row314FootRank.b6561_1881 ++
    Row314FootRank.b6561_2826 ++
    Row314FootRank.b6561_5013 ++
    Row314FootRank.b6561_1110 ++
    Row314FootRank.b6561_5844 ++
    Row314FootRank.b6561_5466 ++
    Row314FootRank.b6561_5421 ++
    Row314FootRank.b6561_561 ++
    Row314FootRank.b6561_4632 ++
    Row314FootRank.b6561_5361 ++
    Row314FootRank.b6561_2191 ++
    Row314FootRank.b6561_3649 ++
    Row314FootRank.b6561_5836 ++
    Row314FootRank.b6561_76 ++
    Row314FootRank.b6561_3721 ++
    Row314FootRank.b6561_5173 ++
    Row314FootRank.b6561_299 ++
    Row314FootRank.b6561_5402 ++
    Row314FootRank.b6561_1757 ++
    Row314FootRank.b6561_3458 ++
    Row314FootRank.b6561_749 ++
    Row314FootRank.b6561_4934 ++
    Row314FootRank.b6561_4205 ++
    Row314FootRank.b6561_2286 ++
    Row314FootRank.b6561_4473 ++
    Row314FootRank.b6561_1470 ++
    Row314FootRank.b6561_987 ++
    Row314FootRank.b6561_1462 ++
    Row314FootRank.b6561_2986 ++
    Row314FootRank.b6561_5123 ++
    Row314FootRank.b27_9 ++
    Row314FootRank.b27_13 ++
    Row314FootRank.b81_25

theorem shardGates_length : shardGates.length = 1221 := by
  decide

/-- Every shard gate fails the Nat gcd test against every
non-survivor founder. -/
theorem shard_all_fail :
    shardGates.all (fun g => foundersNat.all (fun AM =>
      decide (g.form.constant % Nat.gcd AM.2 g.form.slope
        ≠ AM.1 % Nat.gcd AM.2 g.form.slope))) = true := by
  decide

end CollatzConjecture.B19KeepFootShard0
