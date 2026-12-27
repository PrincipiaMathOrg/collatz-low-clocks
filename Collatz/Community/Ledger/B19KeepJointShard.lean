import Mathlib
import Collatz.Community.Ledger.B19OccurrenceForms
import Collatz.Community.Ledger.Row314JointInteriorCore

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 Keep catalogue joint shard (stage 5 draft)

All 71 JointInterior PathData books (576 receipts) of the 11618-gate Keep catalogue, imported directly from Row314JointInteriorCore so the gate data
is the ledger data, not a Python extraction. For each of
the ten non-survivor founders (stage 4
`nonSurvivorFounders`, here as Nat pairs), every gate in
the shard fails the gcd test, checked by `decide` on the
Nat form `c % gcd M d != A % gcd M d`, with a bridge to
the Int dvd form used by `catalogue_no_hit`.

Not proved: foot/low/small/image
catalogue components, catalogue completeness as a Keep
superset, occurrence completeness, exclusion, MarkedRows
i=18.
-/

namespace CollatzConjecture.B19KeepJointShard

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
    Row314JointInterior.b4608_1202 ++
    Row314JointInterior.b4608_2738 ++
    Row314JointInterior.b13824_178 ++
    Row314JointInterior.b13824_10930 ++
    Row314JointInterior.b13824_12466 ++
    Row314JointInterior.b13824_11442 ++
    Row314JointInterior.b13824_12978 ++
    Row314JointInterior.b13824_4274 ++
    Row314JointInterior.b13824_8882 ++
    Row314JointInterior.b41472_18610 ++
    Row314JointInterior.b41472_9394 ++
    Row314JointInterior.b41472_23218 ++
    Row314JointInterior.b41472_37042 ++
    Row314JointInterior.b41472_1714 ++
    Row314JointInterior.b41472_15538 ++
    Row314JointInterior.b41472_17074 ++
    Row314JointInterior.b41472_7858 ++
    Row314JointInterior.b41472_21682 ++
    Row314JointInterior.b41472_35506 ++
    Row314JointInterior.b41472_28338 ++
    Row314JointInterior.b41472_16050 ++
    Row314JointInterior.b41472_29874 ++
    Row314JointInterior.b41472_6834 ++
    Row314JointInterior.b41472_3762 ++
    Row314JointInterior.b41472_17586 ++
    Row314JointInterior.b41472_22194 ++
    Row314JointInterior.b41472_13490 ++
    Row314JointInterior.b41472_41138 ++
    Row314JointInterior.b124416_46258 ++
    Row314JointInterior.b124416_73906 ++
    Row314JointInterior.b124416_115378 ++
    Row314JointInterior.b124416_6322 ++
    Row314JointInterior.b124416_89266 ++
    Row314JointInterior.b124416_20146 ++
    Row314JointInterior.b124416_103090 ++
    Row314JointInterior.b124416_33970 ++
    Row314JointInterior.b124416_44722 ++
    Row314JointInterior.b124416_86194 ++
    Row314JointInterior.b124416_113842 ++
    Row314JointInterior.b124416_42162 ++
    Row314JointInterior.b124416_60594 ++
    Row314JointInterior.b124416_32946 ++
    Row314JointInterior.b124416_9906 ++
    Row314JointInterior.b124416_51378 ++
    Row314JointInterior.b124416_23730 ++
    Row314JointInterior.b124416_65202 ++
    Row314JointInterior.b124416_106674 ++
    Row314JointInterior.b124416_37554 ++
    Row314JointInterior.b124416_79026 ++
    Row314JointInterior.b124416_20658 ++
    Row314JointInterior.b124416_103602 ++
    Row314JointInterior.b124416_75954 ++
    Row314JointInterior.b124416_31410 ++
    Row314JointInterior.b124416_114354 ++
    Row314JointInterior.b124416_8370 ++
    Row314JointInterior.b124416_49842 ++
    Row314JointInterior.b124416_77490 ++
    Row314JointInterior.b124416_27314 ++
    Row314JointInterior.b41472_100 ++
    Row314JointInterior.b41472_9316 ++
    Row314JointInterior.b41472_23140 ++
    Row314JointInterior.b41472_2404 ++
    Row314JointInterior.b41472_30052 ++
    Row314JointInterior.b41472_34660 ++
    Row314JointInterior.b41472_19684 ++
    Row314JointInterior.b41472_33508 ++
    Row314JointInterior.b41472_10468 ++
    Row314JointInterior.b41472_31204 ++
    Row314JointInterior.b41472_12772 ++
    Row314JointInterior.b41472_26596 ++
    Row314JointInterior.b41472_40420

theorem shardGates_length : shardGates.length = 576 := by
  decide

/-- Every shard gate fails the Nat gcd test against every
non-survivor founder. -/
theorem shard_all_fail :
    shardGates.all (fun g => foundersNat.all (fun AM =>
      decide (g.1.form.constant % Nat.gcd AM.2 g.1.form.slope
        ≠ AM.1 % Nat.gcd AM.2 g.1.form.slope))) = true := by
  decide

end CollatzConjecture.B19KeepJointShard
