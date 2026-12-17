import Mathlib
import Collatz.Community.Ledger.B19OccurrenceForms
import Collatz.Community.Ledger.Row314JointCheapData00
import Collatz.Community.Ledger.Row314JointCheapData01
import Collatz.Community.Ledger.Row314JointCheapData02
import Collatz.Community.Ledger.Row314JointCheapData03
import Collatz.Community.Ledger.Row314JointCheapData04
import Collatz.Community.Ledger.Row314JointCheapData05
import Collatz.Community.Ledger.Row314JointCheapData06
import Collatz.Community.Ledger.Row314JointCheapData07
import Collatz.Community.Ledger.Row314JointCheapData08
import Collatz.Community.Ledger.Row314JointCheapData09
import Collatz.Community.Ledger.Row314JointCheapData10
import Collatz.Community.Ledger.Row314JointCheapData11
import Collatz.Community.Ledger.Row314JointCheapData12

set_option maxRecDepth 100000
set_option maxHeartbeats 6400000

/-!
# Joint B19 Keep catalogue low shard (stage 5 draft)

All 199 JointCheap low books (485 gates) of the 11618-gate Keep catalogue, imported directly from Row314JointCheapData files so the gate data
is the ledger data, not a Python extraction. For each of
the ten non-survivor founders (stage 4
`nonSurvivorFounders`, here as Nat pairs), every gate in
the shard fails the gcd test, checked by `decide` on the
Nat form `c % gcd M d != A % gcd M d`, with a bridge to
the Int dvd form used by `catalogue_no_hit`.

Not proved: foot/joint/small/image
catalogue components, catalogue completeness as a Keep
superset, occurrence completeness, exclusion, MarkedRows
i=18.
-/

namespace CollatzConjecture.B19KeepLowShard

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
    Row314JointCheap.book243_123 ++
    Row314JointCheap.book729_13 ++
    Row314JointCheap.book729_48 ++
    Row314JointCheap.book729_67 ++
    Row314JointCheap.book729_76 ++
    Row314JointCheap.book729_87 ++
    Row314JointCheap.book729_90 ++
    Row314JointCheap.book729_114 ++
    Row314JointCheap.book729_131 ++
    Row314JointCheap.book729_170 ++
    Row314JointCheap.book729_185 ++
    Row314JointCheap.book729_212 ++
    Row314JointCheap.book729_218 ++
    Row314JointCheap.book729_220 ++
    Row314JointCheap.book729_222 ++
    Row314JointCheap.book729_256 ++
    Row314JointCheap.book729_259 ++
    Row314JointCheap.book729_357 ++
    Row314JointCheap.book729_413 ++
    Row314JointCheap.book729_548 ++
    Row314JointCheap.book729_600 ++
    Row314JointCheap.book729_653 ++
    Row314JointCheap.book729_656 ++
    Row314JointCheap.book729_110 ++
    Row314JointCheap.book6561_3669 ++
    Row314JointCheap.book19683_6061 ++
    Row314JointCheap.book19683_9545 ++
    Row314JointCheap.book19683_11339 ++
    Row314JointCheap.book19683_19383 ++
    Row314JointCheap.book59049_1907 ++
    Row314JointCheap.book59049_11040 ++
    Row314JointCheap.book59049_13283 ++
    Row314JointCheap.book59049_17342 ++
    Row314JointCheap.book59049_28383 ++
    Row314JointCheap.book59049_30996 ++
    Row314JointCheap.book59049_34558 ++
    Row314JointCheap.book59049_35429 ++
    Row314JointCheap.book59049_39862 ++
    Row314JointCheap.book59049_49315 ++
    Row314JointCheap.book59049_49883 ++
    Row314JointCheap.book59049_50163 ++
    Row314JointCheap.book177147_1320 ++
    Row314JointCheap.book177147_26511 ++
    Row314JointCheap.book177147_31299 ++
    Row314JointCheap.book177147_31725 ++
    Row314JointCheap.book177147_36158 ++
    Row314JointCheap.book177147_36368 ++
    Row314JointCheap.book177147_40591 ++
    Row314JointCheap.book177147_45450 ++
    Row314JointCheap.book177147_77120 ++
    Row314JointCheap.book177147_90211 ++
    Row314JointCheap.book177147_90845 ++
    Row314JointCheap.book177147_90950 ++
    Row314JointCheap.book177147_95065 ++
    Row314JointCheap.book177147_95485 ++
    Row314JointCheap.book177147_118716 ++
    Row314JointCheap.book177147_125374 ++
    Row314JointCheap.book177147_139886 ++
    Row314JointCheap.book177147_142709 ++
    Row314JointCheap.book177147_161154 ++
    Row314JointCheap.book531441_12771 ++
    Row314JointCheap.book531441_39815 ++
    Row314JointCheap.book531441_58166 ++
    Row314JointCheap.book531441_60007 ++
    Row314JointCheap.book531441_70251 ++
    Row314JointCheap.book531441_106812 ++
    Row314JointCheap.book531441_132630 ++
    Row314JointCheap.book531441_139064 ++
    Row314JointCheap.book531441_152207 ++
    Row314JointCheap.book531441_194351 ++
    Row314JointCheap.book531441_234304 ++
    Row314JointCheap.book531441_243024 ++
    Row314JointCheap.book531441_247398 ++
    Row314JointCheap.book531441_258515 ++
    Row314JointCheap.book531441_287941 ++
    Row314JointCheap.book531441_288392 ++
    Row314JointCheap.book531441_301344 ++
    Row314JointCheap.book531441_347801 ++
    Row314JointCheap.book531441_372923 ++
    Row314JointCheap.book531441_375931 ++
    Row314JointCheap.book531441_422386 ++
    Row314JointCheap.book531441_469824 ++
    Row314JointCheap.book531441_469972 ++
    Row314JointCheap.book531441_486890 ++
    Row314JointCheap.book531441_508794 ++
    Row314JointCheap.book1594323_58757 ++
    Row314JointCheap.book1594323_69704 ++
    Row314JointCheap.book1594323_125617 ++
    Row314JointCheap.book1594323_136727 ++
    Row314JointCheap.book1594323_180467 ++
    Row314JointCheap.book1594323_190718 ++
    Row314JointCheap.book1594323_216465 ++
    Row314JointCheap.book1594323_229703 ++
    Row314JointCheap.book1594323_240337 ++
    Row314JointCheap.book1594323_251573 ++
    Row314JointCheap.book1594323_253554 ++
    Row314JointCheap.book1594323_306827 ++
    Row314JointCheap.book1594323_314753 ++
    Row314JointCheap.book1594323_405728 ++
    Row314JointCheap.book1594323_541942 ++
    Row314JointCheap.book1594323_617193 ++
    Row314JointCheap.book1594323_629924 ++
    Row314JointCheap.book1594323_937169 ++
    Row314JointCheap.book1594323_1025998 ++
    Row314JointCheap.book1594323_1086558 ++
    Row314JointCheap.book1594323_1103357 ++
    Row314JointCheap.book1594323_1161365 ++
    Row314JointCheap.book1594323_1181938 ++
    Row314JointCheap.book1594323_1184577 ++
    Row314JointCheap.book1594323_1188499 ++
    Row314JointCheap.book1594323_1229472 ++
    Row314JointCheap.book1594323_1269418 ++
    Row314JointCheap.book1594323_1274867 ++
    Row314JointCheap.book1594323_1411052 ++
    Row314JointCheap.book1594323_1471500 ++
    Row314JointCheap.book1594323_1516895 ++
    Row314JointCheap.book1594323_1522138 ++
    Row314JointCheap.book1594323_1592632 ++
    Row314JointCheap.book4782969_57311 ++
    Row314JointCheap.book4782969_125118 ++
    Row314JointCheap.book4782969_167965 ++
    Row314JointCheap.book4782969_245322 ++
    Row314JointCheap.book4782969_290717 ++
    Row314JointCheap.book4782969_426902 ++
    Row314JointCheap.book4782969_608482 ++
    Row314JointCheap.book4782969_944609 ++
    Row314JointCheap.book4782969_971487 ++
    Row314JointCheap.book4782969_1062834 ++
    Row314JointCheap.book4782969_1157301 ++
    Row314JointCheap.book4782969_1197733 ++
    Row314JointCheap.book4782969_1202696 ++
    Row314JointCheap.book4782969_1204686 ++
    Row314JointCheap.book4782969_1250081 ++
    Row314JointCheap.book4782969_1338881 ++
    Row314JointCheap.book4782969_1386266 ++
    Row314JointCheap.book4782969_1520461 ++
    Row314JointCheap.book4782969_1567846 ++
    Row314JointCheap.book4782969_1719441 ++
    Row314JointCheap.book4782969_1762288 ++
    Row314JointCheap.book4782969_1839645 ++
    Row314JointCheap.book4782969_1885040 ++
    Row314JointCheap.book4782969_2021225 ++
    Row314JointCheap.book4782969_2202805 ++
    Row314JointCheap.book4782969_2270373 ++
    Row314JointCheap.book4782969_2425103 ++
    Row314JointCheap.book4782969_2447239 ++
    Row314JointCheap.book4782969_2536109 ++
    Row314JointCheap.book4782969_2766275 ++
    Row314JointCheap.book4782969_3023717 ++
    Row314JointCheap.book4782969_3050817 ++
    Row314JointCheap.book4782969_3116427 ++
    Row314JointCheap.book4782969_3160862 ++
    Row314JointCheap.book4782969_3305967 ++
    Row314JointCheap.book4782969_3532383 ++
    Row314JointCheap.book4782969_3553441 ++
    Row314JointCheap.book4782969_3577778 ++
    Row314JointCheap.book4782969_3586246 ++
    Row314JointCheap.book4782969_3612644 ++
    Row314JointCheap.book4782969_3681016 ++
    Row314JointCheap.book4782969_3713963 ++
    Row314JointCheap.book4782969_3895543 ++
    Row314JointCheap.book4782969_4251480 ++
    Row314JointCheap.book4782969_4360598 ++
    Row314JointCheap.book4782969_4698510 ++
    Row314JointCheap.book14348907_1677078 ++
    Row314JointCheap.book14348907_1866921 ++
    Row314JointCheap.book14348907_3082198 ++
    Row314JointCheap.book14348907_3236409 ++
    Row314JointCheap.book14348907_4625800 ++
    Row314JointCheap.book14348907_5076476 ++
    Row314JointCheap.book14348907_6614446 ++
    Row314JointCheap.book14348907_6823207 ++
    Row314JointCheap.book14348907_7744462 ++
    Row314JointCheap.book14348907_8382538 ++
    Row314JointCheap.book14348907_9978504 ++
    Row314JointCheap.book14348907_10652795 ++
    Row314JointCheap.book14348907_11288411 ++
    Row314JointCheap.book14348907_11424596 ++
    Row314JointCheap.book14348907_11865029 ++
    Row314JointCheap.book14348907_12418919 ++
    Row314JointCheap.book14348907_12748091 ++
    Row314JointCheap.book14348907_12847742 ++
    Row314JointCheap.book14348907_12983927 ++
    Row314JointCheap.book14348907_13030595 ++
    Row314JointCheap.book43046721_664615 ++
    Row314JointCheap.book43046721_3274398 ++
    Row314JointCheap.book43046721_3355236 ++
    Row314JointCheap.book43046721_5129819 ++
    Row314JointCheap.book43046721_5915555 ++
    Row314JointCheap.book43046721_6657523 ++
    Row314JointCheap.book43046721_7982116 ++
    Row314JointCheap.book43046721_13102754 ++
    Row314JointCheap.book43046721_16346087 ++
    Row314JointCheap.book43046721_22850272 ++
    Row314JointCheap.book43046721_24216300 ++
    Row314JointCheap.book43046721_27315476 ++
    Row314JointCheap.book43046721_28390857 ++
    Row314JointCheap.book43046721_31040043 ++
    Row314JointCheap.book43046721_33963818

theorem shardGates_length : shardGates.length = 485 := by
  decide

/-- Every shard gate fails the Nat gcd test against every
non-survivor founder. -/
theorem shard_all_fail :
    shardGates.all (fun g => foundersNat.all (fun AM =>
      decide (g.form.constant % Nat.gcd AM.2 g.form.slope
        ≠ AM.1 % Nat.gcd AM.2 g.form.slope))) = true := by
  decide

end CollatzConjecture.B19KeepLowShard
