import Collatz.Community.Ledger.Row224OffsetCoverage19B
import Collatz.Community.Ledger.Row224OffsetCoverage19C
import Collatz.Community.Ledger.Row224OffsetCoverage19A
import Collatz.Community.Ledger.Row224OffsetCoverage21A

/-! Five complete row-224 roots from reusable interval recipes
and the earlier certified cofactor geometry. -/
namespace CollatzConjecture.Row224FiveMoreRoots
open TriplingNineStackedThree Row224OffsetWalks Row224OffsetCoverTree
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

open private row20 from Collatz.Community.Ledger.Row224OffsetCoverage19B
private def forms19_302989330 : Array (GateForm) := #[
  ⟨0,0,1,1,-9⟩, ⟨-16,10,59049,65536,4192972⟩, ⟨-35,22,31381059609,34359738368,2537675333132⟩, ⟨-8,5,243,256,18436⟩,
  ⟨2,-2,4,9,-1453⟩, ⟨3,-2,8,9,-4076⟩]

private def forms19_30298933 (index : ℕ) : GateForm :=
  match index / 48 with
  | 0 => forms19_302989330[index % 48]?.getD default
  | _ => default

private def recipes19_302989330 : Array (Recipe) := #[
  ⟨false,[],[0,1,2,3,4]⟩, ⟨false,[],[0,1,2,3,5]⟩]

private def recipes19_30298933 (index : ℕ) : Recipe :=
  match index / 48 with
  | 0 => recipes19_302989330[index % 48]?.getD default
  | _ => default

private def tree19_30298933_1 : Tree := .three .leaf .leaf .leaf
private def tree19_30298933_2 : Tree := .two .leaf .leaf
private def tree19_30298933_3 : Tree := .three tree19_30298933_2 tree19_30298933_2 .leaf
private def tree19_30298933_4 : Tree := .three .leaf tree19_30298933_1 tree19_30298933_1
private def tree19_30298933_5 : Tree := .two .leaf tree19_30298933_4
private def tree19_30298933_6 : Tree := .two tree19_30298933_5 .leaf
private def tree19_30298933_7 : Tree := .two tree19_30298933_2 tree19_30298933_6
private def tree19_30298933_8 : Tree := .two tree19_30298933_2 tree19_30298933_7
private def tree19_30298933_9 : Tree := .two tree19_30298933_8 tree19_30298933_2
private def tree19_30298933_10 : Tree := .two tree19_30298933_4 tree19_30298933_9
private def tree19_30298933_11 : Tree := .three tree19_30298933_1 tree19_30298933_1 .leaf
private def tree19_30298933_12 : Tree := .two tree19_30298933_11 .leaf
private def tree19_30298933_13 : Tree := .two tree19_30298933_10 tree19_30298933_12
private def tree19_30298933_14 : Tree := .two tree19_30298933_3 tree19_30298933_13
private def tree19_30298933_15 : Tree := .three tree19_30298933_1 .leaf tree19_30298933_14
private def whole19_30298933 : Row :=
  ⟨30298933, 6912, true, [18140,1815,56236,110657,203175,366434,312012,475273,533344,1513669,642949,3580864,93308,47192,374479,156799,482552],
    row20.fresh ++ [(8,3,2081,0),(8,3,5921,1)].map (decode forms19_30298933 recipes19_30298933 19 23 30298933)⟩

private theorem whole19_30298933_checked : whole19_30298933.check 19 23 = true :=
  check_of_tree 19 23 whole19_30298933 tree19_30298933_15 (by decide +kernel)

private theorem callback19_30298933 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^19*n) (cofactor : n % 75497472 = 30298933)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  apply whole19_30298933.sound hp 19 23 whole19_30298933_checked k n height _ below
  simpa [Row.paid, whole19_30298933] using cofactor

open private row32 from Collatz.Community.Ledger.Row224OffsetCoverage19C
private def forms19_550081810 : Array (GateForm) := #[
  ⟨0,0,1,1,-9⟩, ⟨-37,21,10460353203,137438953472,1151460805124⟩, ⟨-5,3,27,32,2372⟩]

private def forms19_55008181 (index : ℕ) : GateForm :=
  match index / 48 with
  | 0 => forms19_550081810[index % 48]?.getD default
  | _ => default

private def recipes19_550081810 : Array (Recipe) := #[
  ⟨false,[],[0,1,2]⟩]

private def recipes19_55008181 (index : ℕ) : Recipe :=
  match index / 48 with
  | 0 => recipes19_550081810[index % 48]?.getD default
  | _ => default

private def tree19_55008181_1 : Tree := .two .leaf .leaf
private def tree19_55008181_2 : Tree := .three .leaf .leaf .leaf
private def tree19_55008181_3 : Tree := .three tree19_55008181_2 .leaf tree19_55008181_2
private def tree19_55008181_4 : Tree := .two tree19_55008181_3 tree19_55008181_1
private def tree19_55008181_5 : Tree := .two tree19_55008181_4 tree19_55008181_1
private def tree19_55008181_6 : Tree := .two tree19_55008181_5 tree19_55008181_1
private def tree19_55008181_7 : Tree := .two tree19_55008181_1 tree19_55008181_6
private def tree19_55008181_8 : Tree := .two tree19_55008181_1 tree19_55008181_7
private def tree19_55008181_9 : Tree := .two tree19_55008181_2 tree19_55008181_2
private def tree19_55008181_10 : Tree := .three tree19_55008181_1 .leaf .leaf
private def tree19_55008181_11 : Tree := .three .leaf tree19_55008181_1 .leaf
private def tree19_55008181_12 : Tree := .three tree19_55008181_9 tree19_55008181_10 tree19_55008181_11
private def tree19_55008181_13 : Tree := .two tree19_55008181_8 tree19_55008181_12
private def tree19_55008181_14 : Tree := .two tree19_55008181_13 tree19_55008181_2
private def tree19_55008181_15 : Tree := .three tree19_55008181_14 tree19_55008181_2 .leaf
private def whole19_55008181 : Row :=
  ⟨55008181, 6912, true, [74415,36280,19955,128797,3632,166930,58092,384611,335035,2292961,1205755,3163681,116161,2076475,770395,2728321,1422241,3382555,172517,63677,281357],
    row32.fresh ++ [(7,3,1956,0),(7,3,2340,0)].map (decode forms19_55008181 recipes19_55008181 19 23 55008181)⟩

private theorem whole19_55008181_checked : whole19_55008181.check 19 23 = true :=
  check_of_tree 19 23 whole19_55008181 tree19_55008181_15 (by decide +kernel)

private theorem callback19_55008181 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^19*n) (cofactor : n % 75497472 = 55008181)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  apply whole19_55008181.sound hp 19 23 whole19_55008181_checked k n height _ below
  simpa [Row.paid, whole19_55008181] using cofactor

open private row45 from Collatz.Community.Ledger.Row224OffsetCoverage19A
private def forms19_163516690 : Array (GateForm) := #[
  ⟨0,0,1,1,-9⟩, ⟨-16,10,59049,65536,4192972⟩, ⟨-18,10,59049,262144,3799756⟩, ⟨-27,17,129140163,134217728,6478990532⟩,
  ⟨-24,15,14348907,16777216,352653220⟩, ⟨-5,3,27,32,-1948⟩, ⟨-20,10,59049,1048576,-132404⟩, ⟨-45,26,2541865828329,35184372088832,42367372362188⟩,
  ⟨1,-2,2,9,-2693⟩, ⟨-32,20,3486784401,4294967296,313311221932⟩]

private def forms19_16351669 (index : ℕ) : GateForm :=
  match index / 48 with
  | 0 => forms19_163516690[index % 48]?.getD default
  | _ => default

private def recipes19_163516690 : Array (Recipe) := #[
  ⟨false,[],[0,1,2,3,4,5]⟩, ⟨false,[],[6,7,8]⟩, ⟨false,[],[0,9,4,5]⟩]

private def recipes19_16351669 (index : ℕ) : Recipe :=
  match index / 48 with
  | 0 => recipes19_163516690[index % 48]?.getD default
  | _ => default

private def tree19_16351669_1 : Tree := .two .leaf .leaf
private def tree19_16351669_2 : Tree := .two tree19_16351669_1 .leaf
private def tree19_16351669_3 : Tree := .two .leaf tree19_16351669_1
private def tree19_16351669_4 : Tree := .two tree19_16351669_2 tree19_16351669_3
private def tree19_16351669_5 : Tree := .three tree19_16351669_4 .leaf .leaf
private def tree19_16351669_6 : Tree := .three .leaf .leaf .leaf
private def tree19_16351669_7 : Tree := .three tree19_16351669_5 .leaf tree19_16351669_6
private def tree19_16351669_8 : Tree := .two tree19_16351669_7 .leaf
private def tree19_16351669_9 : Tree := .two .leaf tree19_16351669_8
private def tree19_16351669_10 : Tree := .two .leaf tree19_16351669_3
private def tree19_16351669_11 : Tree := .two .leaf tree19_16351669_10
private def tree19_16351669_12 : Tree := .two tree19_16351669_9 tree19_16351669_11
private def tree19_16351669_13 : Tree := .two tree19_16351669_12 tree19_16351669_1
private def tree19_16351669_14 : Tree := .two .leaf tree19_16351669_6
private def tree19_16351669_15 : Tree := .two tree19_16351669_13 tree19_16351669_14
private def tree19_16351669_16 : Tree := .three .leaf tree19_16351669_15 tree19_16351669_6
private def whole19_16351669 : Row :=
  ⟨16351669, 20736, true, [0,38096,92517,146935,21775,185034,130689,293873,192777,410457,628137],
    row45.fresh ++ [(8,3,25,0),(8,3,2617,1),(8,3,3481,2)].map (decode forms19_16351669 recipes19_16351669 19 23 16351669)⟩

private theorem whole19_16351669_checked : whole19_16351669.check 19 23 = true :=
  check_of_tree 19 23 whole19_16351669 tree19_16351669_16 (by decide +kernel)

private theorem callback19_16351669 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^19*n) (cofactor : n % 75497472 = 16351669)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  apply whole19_16351669.sound hp 19 23 whole19_16351669_checked k n height _ below
  simpa [Row.paid, whole19_16351669] using cofactor

theorem callback19 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^19*n)
    (cofactor : n % 75497472 ∈ [30298933,55008181,16351669])
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  simp at cofactor
  rcases cofactor with h | h | h
  · exact callback19_30298933 hp k n height h below
  · exact callback19_55008181 hp k n height h below
  · exact callback19_16351669 hp k n height h below

#print axioms callback19

open private row53 from Collatz.Community.Ledger.Row224OffsetCoverage21A
private def forms21_58192332550 : Array (GateForm) := #[
  ⟨-51,31,617673396283947,2251799813685248,27277265189188772⟩, ⟨-26,16,43046721,67108864,1697591020⟩, ⟨-16,9,19683,65536,-3277244⟩, ⟨-45,27,7625597484987,35184372088832,566975091311972⟩,
  ⟨-27,17,129140163,134217728,-21549445948⟩, ⟨-5,3,27,32,-34492⟩]

private def forms21_5819233255 (index : ℕ) : GateForm :=
  match index / 48 with
  | 0 => forms21_58192332550[index % 48]?.getD default
  | _ => default

private def recipes21_58192332550 : Array (Recipe) := #[
  ⟨false,[],[0,1,2]⟩, ⟨false,[],[3,4,5]⟩]

private def recipes21_5819233255 (index : ℕ) : Recipe :=
  match index / 48 with
  | 0 => recipes21_58192332550[index % 48]?.getD default
  | _ => default

private def tree21_5819233255_1 : Tree := .three .leaf .leaf .leaf
private def tree21_5819233255_2 : Tree := .three .leaf .leaf tree21_5819233255_1
private def tree21_5819233255_3 : Tree := .three tree21_5819233255_1 tree21_5819233255_1 tree21_5819233255_1
private def tree21_5819233255_4 : Tree := .three tree21_5819233255_2 tree21_5819233255_3 .leaf
private def tree21_5819233255_5 : Tree := .two .leaf .leaf
private def tree21_5819233255_6 : Tree := .two tree21_5819233255_4 tree21_5819233255_5
private def tree21_5819233255_7 : Tree := .two .leaf tree21_5819233255_6
private def tree21_5819233255_8 : Tree := .three tree21_5819233255_1 .leaf .leaf
private def tree21_5819233255_9 : Tree := .three tree21_5819233255_8 tree21_5819233255_3 .leaf
private def tree21_5819233255_10 : Tree := .two tree21_5819233255_5 tree21_5819233255_9
private def tree21_5819233255_11 : Tree := .two tree21_5819233255_10 tree21_5819233255_5
private def tree21_5819233255_12 : Tree := .two tree21_5819233255_7 tree21_5819233255_11
private def tree21_5819233255_13 : Tree := .two .leaf tree21_5819233255_12
private def tree21_5819233255_14 : Tree := .two tree21_5819233255_13 tree21_5819233255_1
private def tree21_5819233255_15 : Tree := .two tree21_5819233255_1 tree21_5819233255_14
private def tree21_5819233255_16 : Tree := .three .leaf tree21_5819233255_1 tree21_5819233255_15
private def whole21_5819233255 : Row :=
  ⟨5819233255, 10368, true, [226,19955,74377,128835,47078,264758,155918,212153,429833,647513,1193654,1846656,543959,108687,5332920,320882],
    row53.fresh ++ [(6,4,137,0),(6,4,257,1),(6,4,833,1),(6,4,905,0),(6,4,1409,1),(6,4,1481,0),(6,4,2057,0),(6,4,3137,1),(6,4,3785,0),(6,4,4289,1),(6,4,4673,1),(6,4,4937,0)].map (decode forms21_5819233255 recipes21_5819233255 21 30 5819233255)⟩

private theorem whole21_5819233255_checked : whole21_5819233255.check 21 30 = true :=
  check_of_tree 21 30 whole21_5819233255 tree21_5819233255_16 (by decide +kernel)

private theorem callback21_5819233255 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^21*n) (cofactor : n % 9663676416 = 5819233255)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  apply whole21_5819233255.sound hp 21 30 whole21_5819233255_checked k n height _ below
  simpa [Row.paid, whole21_5819233255] using cofactor

open private row8 from Collatz.Community.Ledger.Row224OffsetCoverage21A
private def forms21_8653014790 : Array (GateForm) := #[
  ⟨0,0,1,1,-9⟩, ⟨-43,27,7625597484987,8796093022208,1198644521469284⟩, ⟨-29,18,387420489,536870912,62321632844⟩, ⟨-9,5,243,512,41732⟩,
  ⟨6,-5,64,243,-4303⟩, ⟨7,-5,128,243,-8687⟩]

private def forms21_865301479 (index : ℕ) : GateForm :=
  match index / 48 with
  | 0 => forms21_8653014790[index % 48]?.getD default
  | _ => default

private def recipes21_8653014790 : Array (Recipe) := #[
  ⟨false,[],[0,1,2,3]⟩, ⟨false,[],[0,1,2,4]⟩, ⟨false,[],[0,1,2,5]⟩]

private def recipes21_865301479 (index : ℕ) : Recipe :=
  match index / 48 with
  | 0 => recipes21_8653014790[index % 48]?.getD default
  | _ => default

private def tree21_865301479_1 : Tree := .three .leaf .leaf .leaf
private def tree21_865301479_2 : Tree := .two .leaf .leaf
private def tree21_865301479_3 : Tree := .three tree21_865301479_1 .leaf .leaf
private def tree21_865301479_4 : Tree := .three .leaf .leaf tree21_865301479_3
private def tree21_865301479_5 : Tree := .three .leaf .leaf tree21_865301479_1
private def tree21_865301479_6 : Tree := .three .leaf tree21_865301479_5 .leaf
private def tree21_865301479_7 : Tree := .three tree21_865301479_1 .leaf tree21_865301479_1
private def tree21_865301479_8 : Tree := .three tree21_865301479_1 tree21_865301479_1 .leaf
private def tree21_865301479_9 : Tree := .three tree21_865301479_7 tree21_865301479_8 tree21_865301479_5
private def tree21_865301479_10 : Tree := .three tree21_865301479_4 tree21_865301479_6 tree21_865301479_9
private def tree21_865301479_11 : Tree := .two tree21_865301479_10 tree21_865301479_2
private def tree21_865301479_12 : Tree := .two tree21_865301479_2 tree21_865301479_11
private def tree21_865301479_13 : Tree := .two tree21_865301479_2 tree21_865301479_12
private def tree21_865301479_14 : Tree := .two tree21_865301479_13 tree21_865301479_2
private def tree21_865301479_15 : Tree := .two tree21_865301479_14 tree21_865301479_2
private def tree21_865301479_16 : Tree := .two tree21_865301479_1 tree21_865301479_15
private def tree21_865301479_17 : Tree := .three tree21_865301479_1 tree21_865301479_16 .leaf
private def whole21_865301479 : Row :=
  ⟨865301479, 31104, true, [36506,1817,56275,110655,87115,1393196,413598,1066639,304794,957796,1284317,1937356,1505380,4444060,743502,2702621,3682182,5641301,5532459,2593779,28820,246500,137660],
    row8.fresh ++ [(6,5,460,0),(6,5,1036,0),(6,5,1228,0),(6,5,2764,0),(6,5,3916,0),(6,5,5068,0),(6,5,6220,0),(6,5,6412,0),(6,5,9484,0),(6,5,10828,0),(6,5,11404,1),(6,5,11596,0),(6,5,13132,0),(6,5,14284,0),(6,5,14668,0),(6,5,15436,2)].map (decode forms21_865301479 recipes21_865301479 21 30 865301479)⟩

private theorem whole21_865301479_checked : whole21_865301479.check 21 30 = true :=
  check_of_tree 21 30 whole21_865301479 tree21_865301479_17 (by decide +kernel)

private theorem callback21_865301479 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^21*n) (cofactor : n % 9663676416 = 865301479)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  apply whole21_865301479.sound hp 21 30 whole21_865301479_checked k n height _ below
  simpa [Row.paid, whole21_865301479] using cofactor

theorem callback21 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^21*n)
    (cofactor : n % 9663676416 ∈ [5819233255,865301479])
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  simp at cofactor
  rcases cofactor with h | h
  · exact callback21_5819233255 hp k n height h below
  · exact callback21_865301479 hp k n height h below

#print axioms callback21

end CollatzConjecture.Row224FiveMoreRoots
