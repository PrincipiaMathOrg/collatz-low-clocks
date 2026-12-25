import Collatz.Ledger.PowerAdjacentWalk

/-!
# Adjacent payments on the low set in the down direction

Generated from exact paths by h1_adjacent_lean.py.
All numerical comparisons and path splits are kernel checked.
-/
namespace CollatzConjecture.PowerAdjacentWalk
set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

abbrev lowDown : Scheme := ⟨.low, 1538, false, true⟩

namespace LowDown7

theorem solved : Solves lowDown 24 7 :=
  leaf [.O,.O,.Z,.H,.I] (by decide +kernel)

#print axioms solved
end LowDown7

namespace LowDown15

private theorem n9_0 : Solves lowDown 216 15 :=
  leaf [.O,.E,.E,.E,.E,.Z,.O,.O,.Z,.H,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n9_3 : Solves lowDown 216 87 :=
  leaf [.O,.E,.E,.E,.E,.Z,.O,.O,.Z,.H,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_6 : Solves lowDown 1944 159 :=
  leaf [.U,.E,.I,.I,.E,.Z,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_33 : Solves lowDown 1944 807 :=
  leaf [.U,.O,.O,.O,.O,.Z,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_60 : Solves lowDown 1944 1455 :=
  leaf [.U,.E,.I,.I,.E,.Z,.O,.H,.H,.H] (by decide +kernel)

private theorem n27_6 : Solves lowDown 648 159 :=
  split n81_6 n81_33 n81_60

private theorem n27_15 : Solves lowDown 648 375 :=
  leaf [.O,.E,.E,.E,.E,.Z,.O,.O,.Z,.H,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.Z,.H,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_24 : Solves lowDown 1944 591 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.Z,.H,.O,.Z,.H,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_51 : Solves lowDown 1944 1239 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.Z,.H,.O,.Z,.H,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_78 : Solves lowDown 5832 1887 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.Z,.H,.H,.H,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.Z,.H,.O,.Z,.H,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_159 : Solves lowDown 5832 3831 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_240 : Solves lowDown 5832 5775 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_78 : Solves lowDown 1944 1887 :=
  split n243_78 n243_159 n243_240

private theorem n27_24 : Solves lowDown 648 591 :=
  split n81_24 n81_51 n81_78

private theorem n9_6 : Solves lowDown 216 159 :=
  split n27_6 n27_15 n27_24

private theorem n3_0 : Solves lowDown 72 15 :=
  split n9_0 n9_3 n9_6

private theorem n27_1 : Solves lowDown 648 39 :=
  leaf [.O,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.Z,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_10 : Solves lowDown 1944 255 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.Z,.H,.O,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_37 : Solves lowDown 1944 903 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n81_64 : Solves lowDown 1944 1551 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n27_10 : Solves lowDown 648 255 :=
  split n81_10 n81_37 n81_64

private theorem n27_19 : Solves lowDown 648 471 :=
  leaf [.O,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.Z,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n9_1 : Solves lowDown 216 39 :=
  split n27_1 n27_10 n27_19

private theorem n27_4 : Solves lowDown 648 111 :=
  leaf [.O,.E,.E,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n27_13 : Solves lowDown 648 327 :=
  leaf [.O,.E,.E,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n81_22 : Solves lowDown 1944 543 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n81_49 : Solves lowDown 1944 1191 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_76 : Solves lowDown 1944 1839 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n27_22 : Solves lowDown 648 543 :=
  split n81_22 n81_49 n81_76

private theorem n9_4 : Solves lowDown 216 111 :=
  split n27_4 n27_13 n27_22

private theorem n81_7 : Solves lowDown 1944 183 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_34 : Solves lowDown 1944 831 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_61 : Solves lowDown 1944 1479 :=
  leaf [.O,.E,.E,.E,.E,.Z,.O,.O,.Z,.H,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.Z,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n27_7 : Solves lowDown 648 183 :=
  split n81_7 n81_34 n81_61

private theorem n81_16 : Solves lowDown 1944 399 :=
  leaf [.O,.O,.O,.Z,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_43 : Solves lowDown 1944 1047 :=
  leaf [.U,.O,.O,.O,.O,.Z,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_70 : Solves lowDown 1944 1695 :=
  leaf [.O,.O,.O,.Z,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_16 : Solves lowDown 648 399 :=
  split n81_16 n81_43 n81_70

private theorem n81_25 : Solves lowDown 1944 615 :=
  leaf [.U,.E,.E,.E,.E,.E,.Z,.O,.O,.Z,.H,.O,.Z,.H,.I,.Z,.H,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_52 : Solves lowDown 1944 1263 :=
  leaf [.U,.E,.E,.E,.E,.E,.Z,.O,.O,.Z,.H,.O,.Z,.H,.I,.Z,.H,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_79 : Solves lowDown 5832 1911 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_160 : Solves lowDown 5832 3855 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.Z,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n243_241 : Solves lowDown 5832 5799 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_79 : Solves lowDown 1944 1911 :=
  split n243_79 n243_160 n243_241

private theorem n27_25 : Solves lowDown 648 615 :=
  split n81_25 n81_52 n81_79

private theorem n9_7 : Solves lowDown 216 183 :=
  split n27_7 n27_16 n27_25

private theorem n3_1 : Solves lowDown 72 39 :=
  split n9_1 n9_4 n9_7

private theorem n9_2 : Solves lowDown 216 63 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.Z,.H,.H,.H,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.Z,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n27_5 : Solves lowDown 648 135 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.Z,.H,.H,.H,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n27_14 : Solves lowDown 648 351 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.Z,.H,.H,.H,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_23 : Solves lowDown 1944 567 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_50 : Solves lowDown 1944 1215 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_77 : Solves lowDown 1944 1863 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.Z,.H,.H,.H,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n27_23 : Solves lowDown 648 567 :=
  split n81_23 n81_50 n81_77

private theorem n9_5 : Solves lowDown 216 135 :=
  split n27_5 n27_14 n27_23

private theorem n9_8 : Solves lowDown 216 207 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.Z,.H,.H,.H,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.Z,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n3_2 : Solves lowDown 72 63 :=
  split n9_2 n9_5 n9_8

theorem solved : Solves lowDown 24 15 :=
  split n3_0 n3_1 n3_2

#print axioms solved
end LowDown15

namespace LowDown27

private theorem n9_0 : Solves lowDown 864 27 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n9_3 : Solves lowDown 864 315 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.Z,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n9_6 : Solves lowDown 864 603 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n3_0 : Solves lowDown 288 27 :=
  split n9_0 n9_3 n9_6

private theorem n9_1 : Solves lowDown 864 123 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n9_4 : Solves lowDown 864 411 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n9_7 : Solves lowDown 864 699 :=
  leaf [.U,.E,.Z,.E,.E,.E,.E,.E,.Z,.O,.O,.Z,.H,.O,.Z,.H,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n3_1 : Solves lowDown 288 123 :=
  split n9_1 n9_4 n9_7

private theorem n9_2 : Solves lowDown 864 219 :=
  leaf [.O,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n9_5 : Solves lowDown 864 507 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n9_8 : Solves lowDown 864 795 :=
  leaf [.O,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n3_2 : Solves lowDown 288 219 :=
  split n9_2 n9_5 n9_8

theorem solved : Solves lowDown 96 27 :=
  split n3_0 n3_1 n3_2

#print axioms solved
end LowDown27

namespace LowDown91

theorem solved : Solves lowDown 96 91 :=
  leaf [.O,.O,.Z,.O,.H,.H] (by decide +kernel)

#print axioms solved
end LowDown91

end CollatzConjecture.PowerAdjacentWalk
