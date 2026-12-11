import Collatz.Community.Ledger.Row224PaidCofactorClasses
import Collatz.Community.Ledger.Row224OffsetCoverage19A
import Collatz.Community.Ledger.Row224OffsetCoverage19B
import Collatz.Community.Ledger.Row224OffsetCoverage19C
import Collatz.Community.Ledger.Row224OffsetCoverage19D
import Collatz.Community.Ledger.Row224OffsetCoverage21A
import Collatz.Community.Ledger.Row224CofactorCensus

/-! The census projects certificates to congruence classes. Bit q
represents the q-th residue of the cofactor parameter in a common grid. -/
namespace CollatzConjecture.Row224OffsetCensus

open Row224IndependentIntervalWalks Row224PaidCofactorClasses Row224OffsetWalks

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private def geometryOk (parent grid root period residue : ℕ) : Bool :=
  decide (0 < period) &&
    decide (period % parent = 0) &&
    decide ((parent*grid) % period = 0) &&
    decide (residue < period) &&
    decide (residue % parent = root)

/-- The quotient is the geometric sum of powers of two over the grid.
Multiplication shifts its set bits to the required residue. -/
private def cellMask (parent grid period residue : ℕ) : ℕ :=
  ((2^grid-1) / (2^(period/parent)-1)) * 2^(residue/parent)

private def countByte : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel+1, n => n%2 + countByte fuel (n/2)

private def countMask : ℕ → ℕ → ℕ → ℕ
  | 0, _, total => total
  | fuel+1, n, total =>
    if n = 0 then total
    else countMask fuel (n/256) (total + countByte 8 (n%256))

private def gainAt (parent width : ℕ) (old : Whole) (fresh : Row) : Option ℕ :=
  let grid := fresh.grid
  if fresh.root == old.residue &&
      decide (0 < grid) && decide (width % grid = 0) &&
      old.children.all (fun c => geometryOk parent grid fresh.root c.period c.residue) &&
      fresh.fresh.all (fun c => geometryOk parent grid fresh.root c.period c.residue) then
    let full := 2^grid-1
    let oldMask := old.children.foldl
      (fun bits c => Nat.lor bits (cellMask parent grid c.period c.residue)) 0
    let freshMask := fresh.fresh.foldl
      (fun bits c => Nat.lor bits (cellMask parent grid c.period c.residue)) 0
    let remaining := Nat.xor full (Nat.lor oldMask freshMask)
    let gain := Nat.land (Nat.xor full oldMask) freshMask
    if (remaining == 0) == fresh.complete then
      some (countMask (grid/8+1) gain 0 * (width/grid))
    else none
  else none

private def checkedSum : List (Option ℕ) → Option ℕ
  | [] => some 0
  | none :: _ => none
  | some a :: xs => (checkedSum xs).map (a+·)

private def batchGain (parent width : ℕ) (old : Array Whole) (fresh : List Row)
    (indices : List ℕ) : Option ℕ :=
  if fresh.length == indices.length then
    checkedSum (List.zipWith (fun row i => old[i]?.bind (fun w => gainAt parent width w row))
      fresh indices)
  else none

open private count from Collatz.Community.Ledger.Row224CofactorCensus

private def old19 : Array Whole := List.toArray slices19
private def part19_0 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19A.rows.drop 0).take 6)
    [0,1,2,3,4,5]

private theorem part19_0_ok : part19_0 = some 10647 := by decide +kernel

private def part19_1 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19A.rows.drop 6).take 6)
    [6,7,8,9,10,11]

private theorem part19_1_ok : part19_1 = some 6959 := by decide +kernel

private def part19_2 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19A.rows.drop 12).take 6)
    [12,13,14,15,16,17]

private theorem part19_2_ok : part19_2 = some 10551 := by decide +kernel

private def part19_3 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19A.rows.drop 18).take 6)
    [18,19,20,21,22,23]

private theorem part19_3_ok : part19_3 = some 10501 := by decide +kernel

private def part19_4 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19A.rows.drop 24).take 6)
    [24,25,26,27,28,29]

private theorem part19_4_ok : part19_4 = some 9092 := by decide +kernel

private def part19_5 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19A.rows.drop 30).take 6)
    [30,31,32,33,34,35]

private theorem part19_5_ok : part19_5 = some 8067 := by decide +kernel

private def part19_6 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19A.rows.drop 36).take 6)
    [36,37,38,39,40,41]

private theorem part19_6_ok : part19_6 = some 6588 := by decide +kernel

private def part19_7 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19A.rows.drop 42).take 6)
    [42,43,44,45,46,47]

private theorem part19_7_ok : part19_7 = some 10943 := by decide +kernel

private def part19_8 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19A.rows.drop 48).take 6)
    [48,49,50,51,52,53]

private theorem part19_8_ok : part19_8 = some 12616 := by decide +kernel

private def part19_9 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19A.rows.drop 54).take 6)
    [54,55,56,57,58,59]

private theorem part19_9_ok : part19_9 = some 7468 := by decide +kernel

private def part19_10 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19A.rows.drop 60).take 6)
    [60,61,62,63,64,65]

private theorem part19_10_ok : part19_10 = some 7673 := by decide +kernel

private def part19_11 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19A.rows.drop 66).take 6)
    [66,67,68,69,70,71]

private theorem part19_11_ok : part19_11 = some 12887 := by decide +kernel

private def part19_12 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19A.rows.drop 72).take 1)
    [72]

private theorem part19_12_ok : part19_12 = some 791 := by decide +kernel

private def part19_13 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19B.rows.drop 0).take 6)
    [73,74,75,76,77,78]

private theorem part19_13_ok : part19_13 = some 12145 := by decide +kernel

private def part19_14 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19B.rows.drop 6).take 6)
    [79,80,81,82,83,84]

private theorem part19_14_ok : part19_14 = some 8020 := by decide +kernel

private def part19_15 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19B.rows.drop 12).take 6)
    [85,86,87,88,89,90]

private theorem part19_15_ok : part19_15 = some 11232 := by decide +kernel

private def part19_16 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19B.rows.drop 18).take 6)
    [91,92,93,94,95,96]

private theorem part19_16_ok : part19_16 = some 7071 := by decide +kernel

private def part19_17 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19B.rows.drop 24).take 6)
    [97,98,99,100,101,102]

private theorem part19_17_ok : part19_17 = some 11108 := by decide +kernel

private def part19_18 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19B.rows.drop 30).take 6)
    [103,104,105,106,107,108]

private theorem part19_18_ok : part19_18 = some 13165 := by decide +kernel

private def part19_19 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19B.rows.drop 36).take 6)
    [109,110,111,112,113,114]

private theorem part19_19_ok : part19_19 = some 10358 := by decide +kernel

private def part19_20 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19B.rows.drop 42).take 6)
    [115,116,117,118,119,120]

private theorem part19_20_ok : part19_20 = some 5046 := by decide +kernel

private def part19_21 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19B.rows.drop 48).take 6)
    [121,122,123,124,125,126]

private theorem part19_21_ok : part19_21 = some 9025 := by decide +kernel

private def part19_22 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19B.rows.drop 54).take 6)
    [127,128,129,130,131,132]

private theorem part19_22_ok : part19_22 = some 8116 := by decide +kernel

private def part19_23 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19B.rows.drop 60).take 6)
    [133,134,135,136,137,138]

private theorem part19_23_ok : part19_23 = some 7383 := by decide +kernel

private def part19_24 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19B.rows.drop 66).take 6)
    [139,140,141,142,143,144]

private theorem part19_24_ok : part19_24 = some 6260 := by decide +kernel

private def part19_25 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19B.rows.drop 72).take 6)
    [145,146,147,148,149,150]

private theorem part19_25_ok : part19_25 = some 9947 := by decide +kernel

private def part19_26 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19C.rows.drop 0).take 6)
    [151,152,153,154,155,156]

private theorem part19_26_ok : part19_26 = some 8601 := by decide +kernel

private def part19_27 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19C.rows.drop 6).take 6)
    [157,158,159,160,161,162]

private theorem part19_27_ok : part19_27 = some 11976 := by decide +kernel

private def part19_28 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19C.rows.drop 12).take 6)
    [163,164,165,166,167,168]

private theorem part19_28_ok : part19_28 = some 11272 := by decide +kernel

private def part19_29 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19C.rows.drop 18).take 6)
    [169,170,171,172,173,174]

private theorem part19_29_ok : part19_29 = some 10545 := by decide +kernel

private def part19_30 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19C.rows.drop 24).take 6)
    [175,176,177,178,179,180]

private theorem part19_30_ok : part19_30 = some 13101 := by decide +kernel

private def part19_31 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19C.rows.drop 30).take 6)
    [181,182,183,184,185,186]

private theorem part19_31_ok : part19_31 = some 9426 := by decide +kernel

private def part19_32 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19C.rows.drop 36).take 6)
    [187,188,189,190,191,192]

private theorem part19_32_ok : part19_32 = some 8642 := by decide +kernel

private def part19_33 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19C.rows.drop 42).take 6)
    [193,194,195,196,197,198]

private theorem part19_33_ok : part19_33 = some 11381 := by decide +kernel

private def part19_34 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19C.rows.drop 48).take 6)
    [199,200,201,202,203,204]

private theorem part19_34_ok : part19_34 = some 15744 := by decide +kernel

private def part19_35 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19C.rows.drop 54).take 6)
    [205,206,207,208,209,210]

private theorem part19_35_ok : part19_35 = some 9366 := by decide +kernel

private def part19_36 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19C.rows.drop 60).take 6)
    [211,212,213,214,215,216]

private theorem part19_36_ok : part19_36 = some 10384 := by decide +kernel

private def part19_37 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19D.rows.drop 0).take 6)
    [217,218,219,220,221,222]

private theorem part19_37_ok : part19_37 = some 12616 := by decide +kernel

private def part19_38 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19D.rows.drop 6).take 6)
    [223,224,225,226,227,228]

private theorem part19_38_ok : part19_38 = some 9641 := by decide +kernel

private def part19_39 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19D.rows.drop 12).take 6)
    [229,230,231,232,233,234]

private theorem part19_39_ok : part19_39 = some 11351 := by decide +kernel

private def part19_40 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19D.rows.drop 18).take 6)
    [235,236,237,238,239,240]

private theorem part19_40_ok : part19_40 = some 7146 := by decide +kernel

private def part19_41 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19D.rows.drop 24).take 6)
    [241,242,243,244,245,246]

private theorem part19_41_ok : part19_41 = some 10831 := by decide +kernel

private def part19_42 : Option ℕ :=
  batchGain 75497472 20736 old19 ((Row224OffsetCoverage19D.rows.drop 30).take 3)
    [247,248,249]

private theorem part19_42_ok : part19_42 = some 3579 := by decide +kernel


/-- The projected new roots are distinct. -/
theorem roots19_distinct : ((Row224OffsetCoverage19A.rows ++ Row224OffsetCoverage19B.rows ++ Row224OffsetCoverage19C.rows ++ Row224OffsetCoverage19D.rows).map Row.root).Nodup := by decide +kernel

def gain19 : Option ℕ := checkedSum [part19_0,part19_1,part19_2,part19_3,part19_4,part19_5,part19_6,part19_7,part19_8,part19_9,part19_10,part19_11,part19_12,part19_13,part19_14,part19_15,part19_16,part19_17,part19_18,part19_19,part19_20,part19_21,part19_22,part19_23,part19_24,part19_25,part19_26,part19_27,part19_28,part19_29,part19_30,part19_31,part19_32,part19_33,part19_34,part19_35,part19_36,part19_37,part19_38,part19_39,part19_40,part19_41,part19_42]

theorem gain19_checked : gain19 = some 409261 := by
  simp [gain19, checkedSum, part19_0_ok, part19_1_ok, part19_2_ok, part19_3_ok, part19_4_ok, part19_5_ok, part19_6_ok, part19_7_ok, part19_8_ok, part19_9_ok, part19_10_ok, part19_11_ok, part19_12_ok, part19_13_ok, part19_14_ok, part19_15_ok, part19_16_ok, part19_17_ok, part19_18_ok, part19_19_ok, part19_20_ok, part19_21_ok, part19_22_ok, part19_23_ok, part19_24_ok, part19_25_ok, part19_26_ok, part19_27_ok, part19_28_ok, part19_29_ok, part19_30_ok, part19_31_ok, part19_32_ok, part19_33_ok, part19_34_ok, part19_35_ok, part19_36_ok, part19_37_ok, part19_38_ok, part19_39_ok, part19_40_ok, part19_41_ok, part19_42_ok]

/-- Remaining subdivisions, with denominator expressed in units of one root.
The prior count comes from the published cofactor census. -/
theorem remaining19 :
    (let old := count 75497472 216 classes19 slices19
     ((old.2-old.1)*96 - (gain19.getD 0), 20736)) =
      (60851, 20736) := by
  rw [Row224CofactorCensus.census19, gain19_checked]
  decide

#print axioms roots19_distinct
#print axioms gain19_checked
#print axioms remaining19

private def old21 : Array Whole := List.toArray slices21
private def part21_0 : Option ℕ :=
  batchGain 9663676416 31104 old21 ((Row224OffsetCoverage21A.rows.drop 0).take 6)
    [0,1,2,3,4,5]

private theorem part21_0_ok : part21_0 = some 11344 := by decide +kernel

private def part21_1 : Option ℕ :=
  batchGain 9663676416 31104 old21 ((Row224OffsetCoverage21A.rows.drop 6).take 6)
    [6,7,8,9,10,11]

private theorem part21_1_ok : part21_1 = some 9852 := by decide +kernel

private def part21_2 : Option ℕ :=
  batchGain 9663676416 31104 old21 ((Row224OffsetCoverage21A.rows.drop 12).take 6)
    [12,13,14,15,16,17]

private theorem part21_2_ok : part21_2 = some 12238 := by decide +kernel

private def part21_3 : Option ℕ :=
  batchGain 9663676416 31104 old21 ((Row224OffsetCoverage21A.rows.drop 18).take 6)
    [18,19,20,21,22,23]

private theorem part21_3_ok : part21_3 = some 13590 := by decide +kernel

private def part21_4 : Option ℕ :=
  batchGain 9663676416 31104 old21 ((Row224OffsetCoverage21A.rows.drop 24).take 6)
    [24,25,26,27,28,29]

private theorem part21_4_ok : part21_4 = some 13284 := by decide +kernel

private def part21_5 : Option ℕ :=
  batchGain 9663676416 31104 old21 ((Row224OffsetCoverage21A.rows.drop 30).take 6)
    [30,31,32,33,34,35]

private theorem part21_5_ok : part21_5 = some 12607 := by decide +kernel

private def part21_6 : Option ℕ :=
  batchGain 9663676416 31104 old21 ((Row224OffsetCoverage21A.rows.drop 36).take 6)
    [36,37,38,39,40,41]

private theorem part21_6_ok : part21_6 = some 12531 := by decide +kernel

private def part21_7 : Option ℕ :=
  batchGain 9663676416 31104 old21 ((Row224OffsetCoverage21A.rows.drop 42).take 6)
    [42,43,44,45,46,47]

private theorem part21_7_ok : part21_7 = some 9911 := by decide +kernel

private def part21_8 : Option ℕ :=
  batchGain 9663676416 31104 old21 ((Row224OffsetCoverage21A.rows.drop 48).take 6)
    [48,49,50,51,52,53]

private theorem part21_8_ok : part21_8 = some 12513 := by decide +kernel

private def part21_9 : Option ℕ :=
  batchGain 9663676416 31104 old21 ((Row224OffsetCoverage21A.rows.drop 54).take 6)
    [54,55,56,57,58,59]

private theorem part21_9_ok : part21_9 = some 11594 := by decide +kernel

private def part21_10 : Option ℕ :=
  batchGain 9663676416 31104 old21 ((Row224OffsetCoverage21A.rows.drop 60).take 6)
    [60,61,62,63,64,65]

private theorem part21_10_ok : part21_10 = some 10746 := by decide +kernel

private def part21_11 : Option ℕ :=
  batchGain 9663676416 31104 old21 ((Row224OffsetCoverage21A.rows.drop 66).take 6)
    [66,67,68,69,70,71]

private theorem part21_11_ok : part21_11 = some 14487 := by decide +kernel

private def part21_12 : Option ℕ :=
  batchGain 9663676416 31104 old21 ((Row224OffsetCoverage21A.rows.drop 72).take 6)
    [72,73,74,75,76,77]

private theorem part21_12_ok : part21_12 = some 13942 := by decide +kernel

private def part21_13 : Option ℕ :=
  batchGain 9663676416 31104 old21 ((Row224OffsetCoverage21A.rows.drop 78).take 6)
    [78,79,80,81,82,83]

private theorem part21_13_ok : part21_13 = some 10922 := by decide +kernel

private def part21_14 : Option ℕ :=
  batchGain 9663676416 31104 old21 ((Row224OffsetCoverage21A.rows.drop 84).take 6)
    [84,85,86,87,88,89]

private theorem part21_14_ok : part21_14 = some 13158 := by decide +kernel

private def part21_15 : Option ℕ :=
  batchGain 9663676416 31104 old21 ((Row224OffsetCoverage21A.rows.drop 90).take 6)
    [90,91,92,93,94,95]

private theorem part21_15_ok : part21_15 = some 13937 := by decide +kernel


/-- The projected new roots are distinct. -/
theorem roots21_distinct : ((Row224OffsetCoverage21A.rows).map Row.root).Nodup := by decide +kernel

def gain21 : Option ℕ := checkedSum [part21_0,part21_1,part21_2,part21_3,part21_4,part21_5,part21_6,part21_7,part21_8,part21_9,part21_10,part21_11,part21_12,part21_13,part21_14,part21_15]

theorem gain21_checked : gain21 = some 196656 := by
  simp [gain21, checkedSum, part21_0_ok, part21_1_ok, part21_2_ok, part21_3_ok, part21_4_ok, part21_5_ok, part21_6_ok, part21_7_ok, part21_8_ok, part21_9_ok, part21_10_ok, part21_11_ok, part21_12_ok, part21_13_ok, part21_14_ok, part21_15_ok]

/-- Remaining subdivisions, with denominator expressed in units of one root.
The prior count comes from the published cofactor census. -/
theorem remaining21 :
    (let old := count 9663676416 324 classes21 slices21
     ((old.2-old.1)*96 - (gain21.getD 0), 31104)) =
      (23184, 31104) := by
  rw [Row224CofactorCensus.census21, gain21_checked]
  decide

#print axioms roots21_distinct
#print axioms gain21_checked
#print axioms remaining21

end CollatzConjecture.Row224OffsetCensus
