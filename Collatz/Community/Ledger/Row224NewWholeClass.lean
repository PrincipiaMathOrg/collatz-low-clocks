import Collatz.Community.Ledger.Row224OffsetCoverage19A
import Collatz.Community.Ledger.Row224OffsetCoverage19B
import Collatz.Community.Ledger.Row224OffsetCoverage19C
import Collatz.Community.Ledger.Row224OffsetCoverage21A

/-! Complete cofactor progressions for physical row 224 at heights 19 and 21.
Each cover adjoins strictly cheaper interval walks to the prior checked row. -/

namespace CollatzConjecture.Row224NewWholeClass
open TriplingNineStackedThree Row224OffsetWalks Row224OffsetCoverTree
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def roots19 : List ℕ := [43211701,15405877,55292725]

open private row61 from Collatz.Community.Ledger.Row224OffsetCoverage19B
private def forms19_432117010 : Array (GateForm) := #[
  ⟨-20,10,59049,1048576,-132404⟩, ⟨-34,21,10460353203,17179869184,-51130037756⟩, ⟨-4,1,3,16,-284⟩, ⟨2,-2,4,9,-508⟩,
  ⟨2,-2,4,9,-238⟩, ⟨4,-3,16,27,-1015⟩, ⟨4,-3,16,27,-8548⟩, ⟨2,-3,4,27,-247⟩]

private def forms19_43211701 (index : ℕ) : GateForm :=
  match index / 48 with
  | 0 => forms19_432117010[index % 48]?.getD default
  | _ => default

private def recipes19_432117010 : Array (Recipe) := #[
  ⟨false,[],[0,1,2,3]⟩, ⟨false,[],[0,1,4]⟩, ⟨false,[],[0,1,5,6]⟩, ⟨false,[],[0,1,7]⟩]

private def recipes19_43211701 (index : ℕ) : Recipe :=
  match index / 48 with
  | 0 => recipes19_432117010[index % 48]?.getD default
  | _ => default

private def tree19_43211701_1 : Tree := .two .leaf .leaf
private def tree19_43211701_2 : Tree := .three .leaf .leaf tree19_43211701_1
private def tree19_43211701_3 : Tree := .three tree19_43211701_1 .leaf .leaf
private def tree19_43211701_4 : Tree := .three tree19_43211701_1 tree19_43211701_1 .leaf
private def tree19_43211701_5 : Tree := .three tree19_43211701_2 tree19_43211701_3 tree19_43211701_4
private def tree19_43211701_6 : Tree := .two .leaf tree19_43211701_1
private def tree19_43211701_7 : Tree := .two tree19_43211701_5 tree19_43211701_6
private def tree19_43211701_8 : Tree := .two tree19_43211701_1 .leaf
private def tree19_43211701_9 : Tree := .two tree19_43211701_8 .leaf
private def tree19_43211701_10 : Tree := .three .leaf .leaf .leaf
private def tree19_43211701_11 : Tree := .three tree19_43211701_10 tree19_43211701_10 tree19_43211701_10
private def tree19_43211701_12 : Tree := .two tree19_43211701_11 .leaf
private def tree19_43211701_13 : Tree := .two .leaf tree19_43211701_12
private def tree19_43211701_14 : Tree := .two tree19_43211701_13 tree19_43211701_1
private def tree19_43211701_15 : Tree := .two tree19_43211701_9 tree19_43211701_14
private def tree19_43211701_16 : Tree := .two .leaf tree19_43211701_15
private def tree19_43211701_17 : Tree := .two tree19_43211701_16 tree19_43211701_10
private def tree19_43211701_18 : Tree := .two tree19_43211701_7 tree19_43211701_17
private def tree19_43211701_19 : Tree := .three .leaf tree19_43211701_18 tree19_43211701_10
private def whole19_43211701 : Row :=
  ⟨43211701, 3456, true, [92699,0,38095,146937,21772,185070,76232,402751,1331620,3291631,244111,2202340,1114831,3073060,1766980,3726991,460900,2420911,192730,410410,628090],
    row61.fresh ++ [(7,3,520,0),(7,3,904,1),(7,3,1288,2),(7,3,1672,3)].map (decode forms19_43211701 recipes19_43211701 19 23 43211701)⟩

private theorem whole19_43211701_checked : whole19_43211701.check 19 23 = true :=
  check_of_tree 19 23 whole19_43211701 tree19_43211701_19 (by decide +kernel)

private theorem callback19_43211701 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^19*n) (cofactor : n % 75497472 = 43211701)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  apply whole19_43211701.sound hp 19 23 whole19_43211701_checked k n height _ below
  simpa [Row.paid, whole19_43211701] using cofactor

open private row43 from Collatz.Community.Ledger.Row224OffsetCoverage19A
private def forms19_154058770 : Array (GateForm) := #[
  ⟨0,0,1,1,-9⟩, ⟨-16,10,59049,65536,4782796⟩, ⟨-7,4,81,128,8876⟩, ⟨-2,-1,1,12,92⟩,
  ⟨-23,14,4782969,8388608,1101814412⟩, ⟨-14,8,6561,16384,1359724⟩, ⟨-41,22,31381059609,2199023255552,991487106572⟩, ⟨-14,7,2187,16384,-764636⟩,
  ⟨-34,21,10460353203,17179869184,1985489766916⟩, ⟨-2,1,3,4,532⟩, ⟨-20,10,59049,1048576,-132404⟩, ⟨-38,23,94143178827,274877906944,1600071784996⟩,
  ⟨-11,6,729,2048,-123124⟩]

private def forms19_15405877 (index : ℕ) : GateForm :=
  match index / 48 with
  | 0 => forms19_154058770[index % 48]?.getD default
  | _ => default

private def recipes19_154058770 : Array (Recipe) := #[
  ⟨false,[],[0,1,2,3]⟩, ⟨false,[],[0,4,5]⟩, ⟨false,[],[6,7]⟩, ⟨false,[],[0,8,9]⟩,
  ⟨false,[],[10,11,12]⟩]

private def recipes19_15405877 (index : ℕ) : Recipe :=
  match index / 48 with
  | 0 => recipes19_154058770[index % 48]?.getD default
  | _ => default

private def tree19_15405877_1 : Tree := .two .leaf .leaf
private def tree19_15405877_2 : Tree := .three tree19_15405877_1 tree19_15405877_1 .leaf
private def tree19_15405877_3 : Tree := .three .leaf .leaf .leaf
private def tree19_15405877_4 : Tree := .three .leaf tree19_15405877_3 tree19_15405877_3
private def tree19_15405877_5 : Tree := .two tree19_15405877_1 .leaf
private def tree19_15405877_6 : Tree := .two .leaf tree19_15405877_1
private def tree19_15405877_7 : Tree := .two tree19_15405877_5 tree19_15405877_6
private def tree19_15405877_8 : Tree := .three tree19_15405877_7 .leaf .leaf
private def tree19_15405877_9 : Tree := .two tree19_15405877_5 tree19_15405877_5
private def tree19_15405877_10 : Tree := .three .leaf .leaf tree19_15405877_9
private def tree19_15405877_11 : Tree := .three tree19_15405877_8 tree19_15405877_10 .leaf
private def tree19_15405877_12 : Tree := .two tree19_15405877_11 tree19_15405877_1
private def tree19_15405877_13 : Tree := .two tree19_15405877_12 .leaf
private def tree19_15405877_14 : Tree := .two tree19_15405877_5 .leaf
private def tree19_15405877_15 : Tree := .two tree19_15405877_14 tree19_15405877_6
private def tree19_15405877_16 : Tree := .two tree19_15405877_13 tree19_15405877_15
private def tree19_15405877_17 : Tree := .two tree19_15405877_4 tree19_15405877_16
private def tree19_15405877_18 : Tree := .two .leaf tree19_15405877_4
private def tree19_15405877_19 : Tree := .two tree19_15405877_17 tree19_15405877_18
private def tree19_15405877_20 : Tree := .two tree19_15405877_2 tree19_15405877_19
private def tree19_15405877_21 : Tree := .three tree19_15405877_20 tree19_15405877_3 .leaf
private def whole19_15405877 : Row :=
  ⟨15405877, 13824, true, [36280,19956,74377,128795,3634,330155,112473,438992,2130093,3109654,2238934,1259373,56440,11343,337538,119858,446703],
    row43.fresh ++ [(8,3,3471,0),(8,3,6543,0),(9,3,15,1),(9,3,6927,2),(9,3,1359,3),(9,3,8271,4),(9,3,3087,1),(9,3,9999,2),(9,3,5199,4),(9,3,12111,3)].map (decode forms19_15405877 recipes19_15405877 19 23 15405877)⟩

private theorem whole19_15405877_checked : whole19_15405877.check 19 23 = true :=
  check_of_tree 19 23 whole19_15405877 tree19_15405877_21 (by decide +kernel)

private theorem callback19_15405877 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^19*n) (cofactor : n % 75497472 = 15405877)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  apply whole19_15405877.sound hp 19 23 whole19_15405877_checked k n height _ below
  simpa [Row.paid, whole19_15405877] using cofactor

open private row33 from Collatz.Community.Ledger.Row224OffsetCoverage19C
private def forms19_552927250 : Array (GateForm) := #[
  ⟨2,-3,4,27,-13450⟩, ⟨-13,5,243,8192,-365308⟩, ⟨-2,-4,1,324,-3268⟩, ⟨4,-4,16,81,-32524⟩,
  ⟨5,-4,32,81,-68693⟩]

private def forms19_55292725 (index : ℕ) : GateForm :=
  match index / 48 with
  | 0 => forms19_552927250[index % 48]?.getD default
  | _ => default

private def recipes19_552927250 : Array (Recipe) := #[
  ⟨false,[],[0]⟩, ⟨false,[],[1]⟩, ⟨false,[],[2]⟩, ⟨false,[],[3]⟩,
  ⟨false,[],[4]⟩]

private def recipes19_55292725 (index : ℕ) : Recipe :=
  match index / 48 with
  | 0 => recipes19_552927250[index % 48]?.getD default
  | _ => default

private def tree19_55292725_1 : Tree := .three .leaf .leaf .leaf
private def tree19_55292725_2 : Tree := .three .leaf tree19_55292725_1 .leaf
private def tree19_55292725_3 : Tree := .three tree19_55292725_1 tree19_55292725_1 tree19_55292725_1
private def tree19_55292725_4 : Tree := .three tree19_55292725_2 tree19_55292725_1 tree19_55292725_3
private def tree19_55292725_5 : Tree := .two .leaf tree19_55292725_4
private def tree19_55292725_6 : Tree := .two tree19_55292725_5 .leaf
private def tree19_55292725_7 : Tree := .two .leaf tree19_55292725_6
private def tree19_55292725_8 : Tree := .two tree19_55292725_7 .leaf
private def tree19_55292725_9 : Tree := .two .leaf tree19_55292725_8
private def tree19_55292725_10 : Tree := .two tree19_55292725_9 tree19_55292725_3
private def tree19_55292725_11 : Tree := .two tree19_55292725_10 tree19_55292725_1
private def tree19_55292725_12 : Tree := .two .leaf tree19_55292725_3
private def tree19_55292725_13 : Tree := .two .leaf tree19_55292725_12
private def tree19_55292725_14 : Tree := .two tree19_55292725_11 tree19_55292725_13
private def tree19_55292725_15 : Tree := .three tree19_55292725_1 .leaf tree19_55292725_14
private def whole19_55292725 : Row :=
  ⟨55292725, 20736, true, [18140,2028,56449,110656,203384,366645,94547,257806,2003920,3473261,425741,2874640,1133200,2602541,1296461,3745360,2439280,3908621,374950,592630,157270],
    row33.fresh ++ [(8,4,2042,0),(8,4,2810,1),(8,4,4346,1),(8,4,6650,1),(8,4,9722,1),(8,4,13562,2),(8,4,15866,0),(8,4,16634,1),(8,4,18170,3),(8,4,20474,4)].map (decode forms19_55292725 recipes19_55292725 19 23 55292725)⟩

private theorem whole19_55292725_checked : whole19_55292725.check 19 23 = true :=
  check_of_tree 19 23 whole19_55292725 tree19_55292725_15 (by decide +kernel)

private theorem callback19_55292725 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^19*n) (cofactor : n % 75497472 = 55292725)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  apply whole19_55292725.sound hp 19 23 whole19_55292725_checked k n height _ below
  simpa [Row.paid, whole19_55292725] using cofactor

theorem callback19 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^19*n)
    (cofactor : n % 75497472 ∈ roots19)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  simp [roots19] at cofactor
  rcases cofactor with h | h | h
  · exact callback19_43211701 hp k n height h below
  · exact callback19_15405877 hp k n height h below
  · exact callback19_55292725 hp k n height h below

#print axioms callback19

def roots21 : List ℕ := [2049078247,4087509991,7940724199,5055411175,994956775]

open private row21 from Collatz.Community.Ledger.Row224OffsetCoverage21A
private def forms21_20490782470 : Array (GateForm) := #[
  ⟨-22,11,177147,4194304,651364⟩, ⟨-52,30,205891132094649,4503599627370496,6789311373414796⟩, ⟨-33,20,3486784401,8589934592,95964485804⟩]

private def forms21_2049078247 (index : ℕ) : GateForm :=
  match index / 48 with
  | 0 => forms21_20490782470[index % 48]?.getD default
  | _ => default

private def recipes21_20490782470 : Array (Recipe) := #[
  ⟨false,[],[0,1,2]⟩]

private def recipes21_2049078247 (index : ℕ) : Recipe :=
  match index / 48 with
  | 0 => recipes21_20490782470[index % 48]?.getD default
  | _ => default

private def tree21_2049078247_1 : Tree := .three .leaf .leaf .leaf
private def tree21_2049078247_2 : Tree := .two .leaf .leaf
private def tree21_2049078247_3 : Tree := .three .leaf .leaf tree21_2049078247_1
private def tree21_2049078247_4 : Tree := .three .leaf tree21_2049078247_3 .leaf
private def tree21_2049078247_5 : Tree := .three .leaf tree21_2049078247_1 tree21_2049078247_1
private def tree21_2049078247_6 : Tree := .three tree21_2049078247_5 .leaf .leaf
private def tree21_2049078247_7 : Tree := .three tree21_2049078247_1 .leaf tree21_2049078247_1
private def tree21_2049078247_8 : Tree := .three .leaf tree21_2049078247_1 .leaf
private def tree21_2049078247_9 : Tree := .three tree21_2049078247_1 tree21_2049078247_1 .leaf
private def tree21_2049078247_10 : Tree := .three tree21_2049078247_7 tree21_2049078247_8 tree21_2049078247_9
private def tree21_2049078247_11 : Tree := .three tree21_2049078247_4 tree21_2049078247_6 tree21_2049078247_10
private def tree21_2049078247_12 : Tree := .two .leaf tree21_2049078247_11
private def tree21_2049078247_13 : Tree := .two tree21_2049078247_2 tree21_2049078247_12
private def tree21_2049078247_14 : Tree := .two tree21_2049078247_13 tree21_2049078247_2
private def tree21_2049078247_15 : Tree := .two .leaf tree21_2049078247_14
private def tree21_2049078247_16 : Tree := .two tree21_2049078247_15 tree21_2049078247_2
private def tree21_2049078247_17 : Tree := .two tree21_2049078247_1 .leaf
private def tree21_2049078247_18 : Tree := .two tree21_2049078247_16 tree21_2049078247_17
private def tree21_2049078247_19 : Tree := .three tree21_2049078247_1 tree21_2049078247_18 .leaf
private def whole21_2049078247 : Row :=
  ⟨2049078247, 15552, true, [56236,32488,86834,36506,1817,110655,413599,1719678,250338,903379,1229898,1882939,141497,794536,1121057,1774096,631277,1284316,5260360,2321680,852340,4988261,3518921,580241,3410079,471399,1940739,520455,85095,302775],
    row21.fresh ++ [(6,5,541,0),(6,5,1693,0),(6,5,2845,0),(6,5,3805,0),(6,5,3997,0),(6,5,4189,0),(6,5,7261,0),(6,5,8605,0),(6,5,8989,0),(6,5,9181,0),(6,5,9373,0),(6,5,10909,0),(6,5,12061,0),(6,5,12445,0),(6,5,13213,0),(6,5,13789,0),(6,5,14365,0),(6,5,14557,0)].map (decode forms21_2049078247 recipes21_2049078247 21 30 2049078247)⟩

private theorem whole21_2049078247_checked : whole21_2049078247.check 21 30 = true :=
  check_of_tree 21 30 whole21_2049078247 tree21_2049078247_19 (by decide +kernel)

private theorem callback21_2049078247 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^21*n) (cofactor : n % 9663676416 = 2049078247)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  apply whole21_2049078247.sound hp 21 30 whole21_2049078247_checked k n height _ below
  simpa [Row.paid, whole21_2049078247] using cofactor


open private row36 from Collatz.Community.Ledger.Row224OffsetCoverage21A
private def forms21_40875099910 : Array (GateForm) := #[
  ⟨-49,28,22876792454961,562949953421312,1168761646092332⟩, ⟨0,-1,1,3,29⟩]

private def forms21_4087509991 (index : ℕ) : GateForm :=
  match index / 48 with
  | 0 => forms21_40875099910[index % 48]?.getD default
  | _ => default

private def recipes21_40875099910 : Array (Recipe) := #[
  ⟨false,[],[0,1]⟩]

private def recipes21_4087509991 (index : ℕ) : Recipe :=
  match index / 48 with
  | 0 => recipes21_40875099910[index % 48]?.getD default
  | _ => default

private def tree21_4087509991_1 : Tree := .three .leaf .leaf .leaf
private def tree21_4087509991_2 : Tree := .two .leaf .leaf
private def tree21_4087509991_3 : Tree := .three .leaf .leaf tree21_4087509991_1
private def tree21_4087509991_4 : Tree := .three tree21_4087509991_3 .leaf .leaf
private def tree21_4087509991_5 : Tree := .three tree21_4087509991_1 tree21_4087509991_1 .leaf
private def tree21_4087509991_6 : Tree := .three .leaf .leaf tree21_4087509991_5
private def tree21_4087509991_7 : Tree := .three .leaf tree21_4087509991_1 .leaf
private def tree21_4087509991_8 : Tree := .three .leaf tree21_4087509991_1 tree21_4087509991_1
private def tree21_4087509991_9 : Tree := .three tree21_4087509991_7 tree21_4087509991_5 tree21_4087509991_8
private def tree21_4087509991_10 : Tree := .three tree21_4087509991_4 tree21_4087509991_6 tree21_4087509991_9
private def tree21_4087509991_11 : Tree := .two tree21_4087509991_2 tree21_4087509991_10
private def tree21_4087509991_12 : Tree := .two tree21_4087509991_11 tree21_4087509991_2
private def tree21_4087509991_13 : Tree := .two tree21_4087509991_12 tree21_4087509991_2
private def tree21_4087509991_14 : Tree := .two tree21_4087509991_2 tree21_4087509991_13
private def tree21_4087509991_15 : Tree := .two tree21_4087509991_14 tree21_4087509991_1
private def tree21_4087509991_16 : Tree := .three tree21_4087509991_1 .leaf tree21_4087509991_15
private def tree21_4087509991_17 : Tree := .two tree21_4087509991_2 tree21_4087509991_2
private def tree21_4087509991_18 : Tree := .two tree21_4087509991_17 tree21_4087509991_2
private def tree21_4087509991_19 : Tree := .two tree21_4087509991_16 tree21_4087509991_18
private def whole21_4087509991 : Row :=
  ⟨4087509991, 31104, true, [36506,1817,56236,110655,193979,411659,629339,740118,1393159,250338,903379,1229898,1882939,141497,794536,1121057,1774096,304756,1610837,1995282,1342120,4280800,4933916,525896,5750140,2049582,4008701,3518922,5478041,580242,2539361,5369199,2430519,961179],
    row36.fresh ++ [(6,5,1072,0),(6,5,2224,0),(6,5,3184,0),(6,5,3376,0),(6,5,3568,0),(6,5,6640,0),(6,5,7984,0),(6,5,8368,0),(6,5,8560,0),(6,5,8752,0),(6,5,10288,0),(6,5,11440,0),(6,5,11824,0),(6,5,12592,0),(6,5,13168,0),(6,5,13744,0),(6,5,13936,0),(6,5,15472,0)].map (decode forms21_4087509991 recipes21_4087509991 21 30 4087509991)⟩

private theorem whole21_4087509991_checked : whole21_4087509991.check 21 30 = true :=
  check_of_tree 21 30 whole21_4087509991 tree21_4087509991_19 (by decide +kernel)

private theorem callback21_4087509991 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^21*n) (cofactor : n % 9663676416 = 4087509991)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  apply whole21_4087509991.sound hp 21 30 whole21_4087509991_checked k n height _ below
  simpa [Row.paid, whole21_4087509991] using cofactor


open private row78 from Collatz.Community.Ledger.Row224OffsetCoverage21A
private def forms21_79407241990 : Array (GateForm) := #[
  ⟨0,0,1,1,-9⟩, ⟨7,-5,128,243,-1802⟩, ⟨7,-5,128,243,1681⟩, ⟨-55,32,1853020188851841,36028797018963968,238630739328048620⟩,
  ⟨1,-1,2,3,244⟩, ⟨5,-4,32,81,3883⟩, ⟨7,-5,128,243,-1775⟩, ⟨7,-5,128,243,13345⟩,
  ⟨-22,11,177147,4194304,-37097372⟩, ⟨7,-5,128,243,13750⟩]

private def forms21_7940724199 (index : ℕ) : GateForm :=
  match index / 48 with
  | 0 => forms21_79407241990[index % 48]?.getD default
  | _ => default

private def recipes21_79407241990 : Array (Recipe) := #[
  ⟨false,[],[0,1]⟩, ⟨false,[],[0,2]⟩, ⟨false,[],[0,3,4]⟩, ⟨false,[],[0,3,5]⟩,
  ⟨false,[],[0,6]⟩, ⟨false,[],[0,7,8]⟩, ⟨false,[],[0,9]⟩]

private def recipes21_7940724199 (index : ℕ) : Recipe :=
  match index / 48 with
  | 0 => recipes21_79407241990[index % 48]?.getD default
  | _ => default

private def tree21_7940724199_1 : Tree := .two .leaf .leaf
private def tree21_7940724199_2 : Tree := .two tree21_7940724199_1 .leaf
private def tree21_7940724199_3 : Tree := .three .leaf .leaf .leaf
private def tree21_7940724199_4 : Tree := .three .leaf .leaf tree21_7940724199_3
private def tree21_7940724199_5 : Tree := .three .leaf .leaf tree21_7940724199_4
private def tree21_7940724199_6 : Tree := .three tree21_7940724199_3 tree21_7940724199_3 tree21_7940724199_3
private def tree21_7940724199_7 : Tree := .three tree21_7940724199_3 .leaf .leaf
private def tree21_7940724199_8 : Tree := .three tree21_7940724199_6 tree21_7940724199_7 tree21_7940724199_3
private def tree21_7940724199_9 : Tree := .three tree21_7940724199_3 .leaf tree21_7940724199_3
private def tree21_7940724199_10 : Tree := .three .leaf tree21_7940724199_9 .leaf
private def tree21_7940724199_11 : Tree := .three tree21_7940724199_5 tree21_7940724199_8 tree21_7940724199_10
private def tree21_7940724199_12 : Tree := .two tree21_7940724199_11 .leaf
private def tree21_7940724199_13 : Tree := .two tree21_7940724199_12 .leaf
private def tree21_7940724199_14 : Tree := .two tree21_7940724199_13 .leaf
private def tree21_7940724199_15 : Tree := .two tree21_7940724199_2 tree21_7940724199_14
private def tree21_7940724199_16 : Tree := .two tree21_7940724199_15 .leaf
private def tree21_7940724199_17 : Tree := .two tree21_7940724199_1 tree21_7940724199_2
private def tree21_7940724199_18 : Tree := .two .leaf tree21_7940724199_17
private def tree21_7940724199_19 : Tree := .two tree21_7940724199_16 tree21_7940724199_18
private def tree21_7940724199_20 : Tree := .two tree21_7940724199_19 tree21_7940724199_3
private def tree21_7940724199_21 : Tree := .three tree21_7940724199_20 .leaf tree21_7940724199_3
private def whole21_7940724199 : Row :=
  ⟨7940724199, 31104, true, [92516,148540,721741,885025,612894,18366,38097,172386,63546,281226,667557,1320596,341036,1647117,776398,1429439,449879,1755958,3936139,997459,2847740,5786420,4044981,1106301],
    row78.fresh ++ [(7,5,408,0),(7,5,1560,1),(7,5,1944,2),(7,5,3864,2),(7,5,7320,3),(7,5,8856,4),(7,5,9240,2),(7,5,10776,2),(7,5,11928,5),(7,5,14232,6),(7,5,17688,3),(7,5,19224,2),(7,5,19608,2),(7,5,21144,2),(7,5,22296,2),(7,5,22680,2),(7,5,24600,2),(7,5,28056,3),(7,5,29592,2),(7,5,29976,2)].map (decode forms21_7940724199 recipes21_7940724199 21 30 7940724199)⟩

private theorem whole21_7940724199_checked : whole21_7940724199.check 21 30 = true :=
  check_of_tree 21 30 whole21_7940724199 tree21_7940724199_21 (by decide +kernel)

private theorem callback21_7940724199 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^21*n) (cofactor : n % 9663676416 = 7940724199)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  apply whole21_7940724199.sound hp 21 30 whole21_7940724199_checked k n height _ below
  simpa [Row.paid, whole21_7940724199] using cofactor


open private row45 from Collatz.Community.Ledger.Row224OffsetCoverage21A
private def forms21_50554111750 : Array (GateForm) := #[
  ⟨1,-2,2,9,8620⟩, ⟨0,0,1,1,-9⟩, ⟨-44,26,2541865828329,17592186044416,387820049793484⟩, ⟨-18,11,177147,262144,17952868⟩,
  ⟨-3,1,3,8,-1948⟩, ⟨6,-4,64,81,-101260⟩, ⟨6,-5,64,243,-10378⟩, ⟨6,-4,64,81,230354⟩,
  ⟨6,-5,64,243,289889⟩, ⟨7,-5,128,243,-2207⟩, ⟨7,-5,128,243,433654⟩, ⟨5,-5,32,243,115393⟩,
  ⟨7,-5,128,243,-1802⟩, ⟨7,-5,128,243,1681⟩, ⟨7,-5,128,243,213820⟩, ⟨0,-2,1,9,3599⟩,
  ⟨4,-4,16,81,-26476⟩, ⟨7,-5,128,243,790⟩, ⟨5,-4,32,81,-32972⟩, ⟨3,-4,8,81,35794⟩,
  ⟨7,-5,128,243,573649⟩, ⟨-1,-5,1,486,-946⟩, ⟨6,-5,64,243,-69508⟩]

private def forms21_5055411175 (index : ℕ) : GateForm :=
  match index / 48 with
  | 0 => forms21_50554111750[index % 48]?.getD default
  | _ => default

private def recipes21_50554111750 : Array (Recipe) := #[
  ⟨false,[0],[1,2,3,4]⟩, ⟨false,[0],[1,2,3,5]⟩, ⟨false,[0],[1,2,3,6]⟩, ⟨false,[7],[1,2,3,4]⟩,
  ⟨false,[8],[1,9]⟩, ⟨false,[10],[1,2,3,4]⟩, ⟨false,[11],[1,2,3,4]⟩, ⟨false,[0],[1,12]⟩,
  ⟨false,[0],[1,13,14]⟩, ⟨false,[15],[1,2,3,16]⟩, ⟨false,[7],[17]⟩, ⟨false,[0],[1,2,3,18]⟩,
  ⟨false,[19],[1,2,3,4]⟩, ⟨false,[20],[1,2,3,21]⟩, ⟨false,[0],[1,2,3,22]⟩]

private def recipes21_5055411175 (index : ℕ) : Recipe :=
  match index / 48 with
  | 0 => recipes21_50554111750[index % 48]?.getD default
  | _ => default

private def tree21_5055411175_1 : Tree := .three .leaf .leaf .leaf
private def tree21_5055411175_2 : Tree := .two .leaf .leaf
private def tree21_5055411175_3 : Tree := .three .leaf .leaf tree21_5055411175_1
private def tree21_5055411175_4 : Tree := .three .leaf tree21_5055411175_1 tree21_5055411175_1
private def tree21_5055411175_5 : Tree := .three tree21_5055411175_1 tree21_5055411175_1 tree21_5055411175_1
private def tree21_5055411175_6 : Tree := .three tree21_5055411175_3 tree21_5055411175_4 tree21_5055411175_5
private def tree21_5055411175_7 : Tree := .three .leaf .leaf tree21_5055411175_3
private def tree21_5055411175_8 : Tree := .three .leaf tree21_5055411175_1 .leaf
private def tree21_5055411175_9 : Tree := .three .leaf tree21_5055411175_8 .leaf
private def tree21_5055411175_10 : Tree := .three tree21_5055411175_6 tree21_5055411175_7 tree21_5055411175_9
private def tree21_5055411175_11 : Tree := .two tree21_5055411175_10 tree21_5055411175_2
private def tree21_5055411175_12 : Tree := .two tree21_5055411175_2 tree21_5055411175_11
private def tree21_5055411175_13 : Tree := .two tree21_5055411175_12 tree21_5055411175_2
private def tree21_5055411175_14 : Tree := .two tree21_5055411175_13 tree21_5055411175_2
private def tree21_5055411175_15 : Tree := .two tree21_5055411175_14 tree21_5055411175_2
private def tree21_5055411175_16 : Tree := .two tree21_5055411175_1 tree21_5055411175_15
private def tree21_5055411175_17 : Tree := .three tree21_5055411175_1 tree21_5055411175_16 .leaf
private def whole21_5055411175 : Row :=
  ⟨5055411175, 31104, true, [36506,1816,56235,110657,195919,1501998,522785,1175824,87422,1393503,413597,1066636,852341,4770582,1832026,3791147,743628,3682179,5532589,2593780,28928,246608,137768],
    row45.fresh ++ [(6,5,1204,0),(6,5,2356,1),(6,5,2932,2),(6,5,3508,3),(6,5,4084,4),(6,5,4660,5),(6,5,4852,6),(6,5,6388,7),(6,5,7540,8),(6,5,7924,9),(6,5,8116,0),(6,5,8692,10),(6,5,9268,11),(6,5,9844,0),(6,5,10036,12),(6,5,11572,0),(6,5,12724,1),(6,5,13108,13),(6,5,13300,0),(6,5,13876,3),(6,5,14452,14),(6,5,15028,0),(6,5,15220,12)].map (decode forms21_5055411175 recipes21_5055411175 21 30 5055411175)⟩

private theorem whole21_5055411175_checked : whole21_5055411175.check 21 30 = true :=
  check_of_tree 21 30 whole21_5055411175 tree21_5055411175_17 (by decide +kernel)

private theorem callback21_5055411175 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^21*n) (cofactor : n % 9663676416 = 5055411175)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  apply whole21_5055411175.sound hp 21 30 whole21_5055411175_checked k n height _ below
  simpa [Row.paid, whole21_5055411175] using cofactor


open private row11 from Collatz.Community.Ledger.Row224OffsetCoverage21A
private def forms21_9949567750 : Array (GateForm) := #[
  ⟨-47,28,22876792454961,140737488355328,1250258650533932⟩, ⟨-42,23,94143178827,4398046511104,-20030551631324⟩, ⟨-4,2,9,16,-5492⟩, ⟨6,-5,64,243,-40132⟩,
  ⟨7,-5,128,243,-89039⟩, ⟨4,-3,16,27,-8548⟩, ⟨4,-5,16,243,-10276⟩]

private def forms21_994956775 (index : ℕ) : GateForm :=
  match index / 48 with
  | 0 => forms21_9949567750[index % 48]?.getD default
  | _ => default

private def recipes21_9949567750 : Array (Recipe) := #[
  ⟨false,[],[0,1,2]⟩, ⟨false,[],[0,1,3]⟩, ⟨false,[],[0,1,4]⟩, ⟨false,[],[0,1,5]⟩,
  ⟨false,[],[0,1,6]⟩]

private def recipes21_994956775 (index : ℕ) : Recipe :=
  match index / 48 with
  | 0 => recipes21_9949567750[index % 48]?.getD default
  | _ => default

private def tree21_994956775_1 : Tree := .three .leaf .leaf .leaf
private def tree21_994956775_2 : Tree := .two .leaf .leaf
private def tree21_994956775_3 : Tree := .two tree21_994956775_2 .leaf
private def tree21_994956775_4 : Tree := .two tree21_994956775_2 tree21_994956775_3
private def tree21_994956775_5 : Tree := .two tree21_994956775_2 tree21_994956775_4
private def tree21_994956775_6 : Tree := .three .leaf tree21_994956775_1 tree21_994956775_1
private def tree21_994956775_7 : Tree := .three tree21_994956775_6 .leaf .leaf
private def tree21_994956775_8 : Tree := .three .leaf tree21_994956775_1 .leaf
private def tree21_994956775_9 : Tree := .three tree21_994956775_8 .leaf .leaf
private def tree21_994956775_10 : Tree := .three .leaf .leaf tree21_994956775_1
private def tree21_994956775_11 : Tree := .three tree21_994956775_1 tree21_994956775_1 tree21_994956775_1
private def tree21_994956775_12 : Tree := .three tree21_994956775_1 tree21_994956775_1 .leaf
private def tree21_994956775_13 : Tree := .three tree21_994956775_10 tree21_994956775_11 tree21_994956775_12
private def tree21_994956775_14 : Tree := .three tree21_994956775_7 tree21_994956775_9 tree21_994956775_13
private def tree21_994956775_15 : Tree := .two .leaf tree21_994956775_14
private def tree21_994956775_16 : Tree := .two tree21_994956775_15 tree21_994956775_2
private def tree21_994956775_17 : Tree := .two tree21_994956775_16 tree21_994956775_2
private def tree21_994956775_18 : Tree := .two .leaf tree21_994956775_3
private def tree21_994956775_19 : Tree := .two tree21_994956775_17 tree21_994956775_18
private def tree21_994956775_20 : Tree := .two tree21_994956775_2 tree21_994956775_2
private def tree21_994956775_21 : Tree := .two tree21_994956775_20 .leaf
private def tree21_994956775_22 : Tree := .two tree21_994956775_21 .leaf
private def tree21_994956775_23 : Tree := .two tree21_994956775_19 tree21_994956775_22
private def tree21_994956775_24 : Tree := .two tree21_994956775_5 tree21_994956775_23
private def tree21_994956775_25 : Tree := .two tree21_994956775_24 tree21_994956775_1
private def tree21_994956775_26 : Tree := .three tree21_994956775_1 tree21_994956775_25 .leaf
private def whole21_994956775 : Row :=
  ⟨994956775, 31104, true, [36506,1815,56237,110656,192089,83249,300929,32656,1338737,359177,1012293,141499,1447578,468018,1121059,689079,3627759,5478040,2539360,797921,4716162,1777482,3736601],
    row11.fresh ++ [(7,5,2119,0),(7,5,3271,0),(7,5,3655,1),(7,5,4039,0),(7,5,5575,0),(7,5,6727,0),(7,5,7879,0),(7,5,9031,2),(7,5,12487,0),(7,5,13639,0),(7,5,14023,3),(7,5,14407,0),(7,5,15943,0),(7,5,17095,0),(7,5,17479,3),(7,5,18247,0),(7,5,19399,0),(7,5,22855,0),(7,5,24007,0),(7,5,24391,3),(7,5,24775,0),(7,5,26311,0),(7,5,27463,0),(7,5,27847,4),(7,5,29767,0)].map (decode forms21_994956775 recipes21_994956775 21 30 994956775)⟩

private theorem whole21_994956775_checked : whole21_994956775.check 21 30 = true :=
  check_of_tree 21 30 whole21_994956775 tree21_994956775_26 (by decide +kernel)

private theorem callback21_994956775 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^21*n) (cofactor : n % 9663676416 = 994956775)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  apply whole21_994956775.sound hp 21 30 whole21_994956775_checked k n height _ below
  simpa [Row.paid, whole21_994956775] using cofactor


theorem callback21 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k n : ℕ) (height : 56+72*k = 2^21*n)
    (cofactor : n % 9663676416 ∈ roots21)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) := by
  simp [roots21] at cofactor
  rcases cofactor with h | h | h | h | h
  · exact callback21_2049078247 hp k n height h below
  · exact callback21_4087509991 hp k n height h below
  · exact callback21_7940724199 hp k n height h below
  · exact callback21_5055411175 hp k n height h below
  · exact callback21_994956775 hp k n height h below

#print axioms callback21

end CollatzConjecture.Row224NewWholeClass
