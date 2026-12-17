import Mathlib
import Collatz.Community.Ledger.B19OccurrenceForms
import Collatz.Community.Ledger.Row314FootData

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 Keep catalogue foot shard 2 (stage 5 draft)

CompanionBook foot books chunk 2 (83 books, 1219 gates) of the 11618-gate Keep catalogue,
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

namespace CollatzConjecture.B19KeepFootShard2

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

/-- Foot shard 2 gates, as ledger Gate lists. -/
def shardGates :=
    Row314FootRank.b729_17 ++
    Row314FootRank.b729_26 ++
    Row314FootRank.b729_34 ++
    Row314FootRank.b729_50 ++
    Row314FootRank.b729_54 ++
    Row314FootRank.b729_57 ++
    Row314FootRank.b729_61 ++
    Row314FootRank.b729_71 ++
    Row314FootRank.b729_75 ++
    Row314FootRank.b729_79 ++
    Row314FootRank.b729_87 ++
    Row314FootRank.b729_96 ++
    Row314FootRank.b729_110 ++
    Row314FootRank.b729_111 ++
    Row314FootRank.b729_132 ++
    Row314FootRank.b729_135 ++
    Row314FootRank.b729_140 ++
    Row314FootRank.b729_143 ++
    Row314FootRank.b729_151 ++
    Row314FootRank.b729_153 ++
    Row314FootRank.b729_156 ++
    Row314FootRank.b729_163 ++
    Row314FootRank.b729_165 ++
    Row314FootRank.b729_168 ++
    Row314FootRank.b729_174 ++
    Row314FootRank.b729_176 ++
    Row314FootRank.b729_179 ++
    Row314FootRank.b729_188 ++
    Row314FootRank.b729_192 ++
    Row314FootRank.b729_196 ++
    Row314FootRank.b729_216 ++
    Row314FootRank.b729_232 ++
    Row314FootRank.b729_245 ++
    Row314FootRank.b729_249 ++
    Row314FootRank.b729_257 ++
    Row314FootRank.b729_260 ++
    Row314FootRank.b729_261 ++
    Row314FootRank.b729_264 ++
    Row314FootRank.b729_277 ++
    Row314FootRank.b729_293 ++
    Row314FootRank.b729_300 ++
    Row314FootRank.b729_304 ++
    Row314FootRank.b729_313 ++
    Row314FootRank.b729_314 ++
    Row314FootRank.b729_319 ++
    Row314FootRank.b729_322 ++
    Row314FootRank.b729_334 ++
    Row314FootRank.b729_336 ++
    Row314FootRank.b729_339 ++
    Row314FootRank.b729_353 ++
    Row314FootRank.b729_354 ++
    Row314FootRank.b729_357 ++
    Row314FootRank.b729_378 ++
    Row314FootRank.b729_386 ++
    Row314FootRank.b729_394 ++
    Row314FootRank.b729_395 ++
    Row314FootRank.b729_396 ++
    Row314FootRank.b729_402 ++
    Row314FootRank.b729_403 ++
    Row314FootRank.b729_406 ++
    Row314FootRank.b729_411 ++
    Row314FootRank.b729_419 ++
    Row314FootRank.b729_422 ++
    Row314FootRank.b729_434 ++
    Row314FootRank.b729_435 ++
    Row314FootRank.b729_437 ++
    Row314FootRank.b729_439 ++
    Row314FootRank.b729_459 ++
    Row314FootRank.b729_461 ++
    Row314FootRank.b729_475 ++
    Row314FootRank.b729_480 ++
    Row314FootRank.b729_484 ++
    Row314FootRank.b729_488 ++
    Row314FootRank.b729_500 ++
    Row314FootRank.b729_504 ++
    Row314FootRank.b729_507 ++
    Row314FootRank.b729_512 ++
    Row314FootRank.b729_520 ++
    Row314FootRank.b729_535 ++
    Row314FootRank.b729_536 ++
    Row314FootRank.b729_540 ++
    Row314FootRank.b729_543 ++
    Row314FootRank.b729_547

theorem shardGates_length : shardGates.length = 1219 := by
  decide

/-- Every shard gate fails the Nat gcd test against every
non-survivor founder. -/
theorem shard_all_fail :
    shardGates.all (fun g => foundersNat.all (fun AM =>
      decide (g.form.constant % Nat.gcd AM.2 g.form.slope
        ≠ AM.1 % Nat.gcd AM.2 g.form.slope))) = true := by
  decide

end CollatzConjecture.B19KeepFootShard2
