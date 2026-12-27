import Collatz.Ledger.PowerAdjacentWalk

/-!
# Adjacent payments on the top set in the down direction

Generated from exact paths by h1_adjacent_lean.py.
All numerical comparisons and path splits are kernel checked.
-/
namespace CollatzConjecture.PowerAdjacentWalk
set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

abbrev topDown : Scheme := ⟨.top, 65536, false, true⟩

namespace TopDown7

private theorem n2187_0 : Solves topDown 52488 7 :=
  leaf [.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_729 : Solves topDown 52488 17503 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1458 : Solves topDown 52488 34999 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_0 : Solves topDown 17496 7 :=
  split n2187_0 n2187_729 n2187_1458

private theorem n2187_243 : Solves topDown 52488 5839 :=
  leaf [.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.I] (by decide +kernel)

private theorem n19683_972 : Solves topDown 472392 23335 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_7533 : Solves topDown 472392 180799 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_14094 : Solves topDown 472392 338263 :=
  leaf [.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n6561_972 : Solves topDown 157464 23335 :=
  split n19683_972 n19683_7533 n19683_14094

private theorem n6561_3159 : Solves topDown 157464 75823 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_5346 : Solves topDown 157464 128311 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_972 : Solves topDown 52488 23335 :=
  split n6561_972 n6561_3159 n6561_5346

private theorem n2187_1701 : Solves topDown 52488 40831 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_243 : Solves topDown 17496 5839 :=
  split n2187_243 n2187_972 n2187_1701

private theorem n2187_486 : Solves topDown 52488 11671 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1215 : Solves topDown 52488 29167 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1944 : Solves topDown 157464 46663 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_4131 : Solves topDown 157464 99151 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_6318 : Solves topDown 157464 151639 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1944 : Solves topDown 52488 46663 :=
  split n6561_1944 n6561_4131 n6561_6318

private theorem n729_486 : Solves topDown 17496 11671 :=
  split n2187_486 n2187_1215 n2187_1944

private theorem n243_0 : Solves topDown 5832 7 :=
  split n729_0 n729_243 n729_486

private theorem n729_81 : Solves topDown 17496 1951 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_324 : Solves topDown 52488 7783 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1053 : Solves topDown 52488 25279 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1782 : Solves topDown 157464 42775 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3969 : Solves topDown 157464 95263 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_6156 : Solves topDown 157464 147751 :=
  leaf [.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.Z,.H,.H] (by decide +kernel)

private theorem n2187_1782 : Solves topDown 52488 42775 :=
  split n6561_1782 n6561_3969 n6561_6156

private theorem n729_324 : Solves topDown 17496 7783 :=
  split n2187_324 n2187_1053 n2187_1782

private theorem n729_567 : Solves topDown 17496 13615 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_81 : Solves topDown 5832 1951 :=
  split n729_81 n729_324 n729_567

private theorem n2187_162 : Solves topDown 52488 3895 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_891 : Solves topDown 52488 21391 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1620 : Solves topDown 52488 38887 :=
  leaf [.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n729_162 : Solves topDown 17496 3895 :=
  split n2187_162 n2187_891 n2187_1620

private theorem n2187_405 : Solves topDown 52488 9727 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1134 : Solves topDown 52488 27223 :=
  leaf [.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1863 : Solves topDown 52488 44719 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_405 : Solves topDown 17496 9727 :=
  split n2187_405 n2187_1134 n2187_1863

private theorem n729_648 : Solves topDown 17496 15559 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_162 : Solves topDown 5832 3895 :=
  split n729_162 n729_405 n729_648

private theorem n81_0 : Solves topDown 1944 7 :=
  split n243_0 n243_81 n243_162

private theorem n2187_27 : Solves topDown 52488 655 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_756 : Solves topDown 157464 18151 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2943 : Solves topDown 157464 70639 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_5130 : Solves topDown 157464 123127 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_756 : Solves topDown 52488 18151 :=
  split n6561_756 n6561_2943 n6561_5130

private theorem n2187_1485 : Solves topDown 52488 35647 :=
  leaf [.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_27 : Solves topDown 17496 655 :=
  split n2187_27 n2187_756 n2187_1485

private theorem n729_270 : Solves topDown 17496 6487 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_513 : Solves topDown 52488 12319 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1242 : Solves topDown 52488 29815 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1971 : Solves topDown 52488 47311 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_513 : Solves topDown 17496 12319 :=
  split n2187_513 n2187_1242 n2187_1971

private theorem n243_27 : Solves topDown 5832 655 :=
  split n729_27 n729_270 n729_513

private theorem n2187_108 : Solves topDown 52488 2599 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_837 : Solves topDown 157464 20095 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3024 : Solves topDown 157464 72583 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_5211 : Solves topDown 157464 125071 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_837 : Solves topDown 52488 20095 :=
  split n6561_837 n6561_3024 n6561_5211

private theorem n2187_1566 : Solves topDown 52488 37591 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_108 : Solves topDown 17496 2599 :=
  split n2187_108 n2187_837 n2187_1566

private theorem n2187_351 : Solves topDown 52488 8431 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1080 : Solves topDown 52488 25927 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1809 : Solves topDown 157464 43423 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3996 : Solves topDown 157464 95911 :=
  leaf [.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6183 : Solves topDown 157464 148399 :=
  leaf [.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1809 : Solves topDown 52488 43423 :=
  split n6561_1809 n6561_3996 n6561_6183

private theorem n729_351 : Solves topDown 17496 8431 :=
  split n2187_351 n2187_1080 n2187_1809

private theorem n2187_594 : Solves topDown 52488 14263 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1323 : Solves topDown 52488 31759 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2052 : Solves topDown 52488 49255 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_594 : Solves topDown 17496 14263 :=
  split n2187_594 n2187_1323 n2187_2052

private theorem n243_108 : Solves topDown 5832 2599 :=
  split n729_108 n729_351 n729_594

private theorem n243_189 : Solves topDown 5832 4543 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_27 : Solves topDown 1944 655 :=
  split n243_27 n243_108 n243_189

private theorem n2187_54 : Solves topDown 52488 1303 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_783 : Solves topDown 52488 18799 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1512 : Solves topDown 52488 36295 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_54 : Solves topDown 17496 1303 :=
  split n2187_54 n2187_783 n2187_1512

private theorem n2187_297 : Solves topDown 52488 7135 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1026 : Solves topDown 52488 24631 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1755 : Solves topDown 52488 42127 :=
  leaf [.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_297 : Solves topDown 17496 7135 :=
  split n2187_297 n2187_1026 n2187_1755

private theorem n729_540 : Solves topDown 17496 12967 :=
  leaf [.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_54 : Solves topDown 5832 1303 :=
  split n729_54 n729_297 n729_540

private theorem n2187_135 : Solves topDown 52488 3247 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_864 : Solves topDown 52488 20743 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1593 : Solves topDown 52488 38239 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_135 : Solves topDown 17496 3247 :=
  split n2187_135 n2187_864 n2187_1593

private theorem n729_378 : Solves topDown 17496 9079 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_621 : Solves topDown 17496 14911 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_135 : Solves topDown 5832 3247 :=
  split n729_135 n729_378 n729_621

private theorem n2187_216 : Solves topDown 52488 5191 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_945 : Solves topDown 52488 22687 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1674 : Solves topDown 52488 40183 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_216 : Solves topDown 17496 5191 :=
  split n2187_216 n2187_945 n2187_1674

private theorem n729_459 : Solves topDown 17496 11023 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_702 : Solves topDown 17496 16855 :=
  leaf [.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_216 : Solves topDown 5832 5191 :=
  split n729_216 n729_459 n729_702

private theorem n81_54 : Solves topDown 1944 1303 :=
  split n243_54 n243_135 n243_216

private theorem n27_0 : Solves topDown 648 7 :=
  split n81_0 n81_27 n81_54

private theorem n81_9 : Solves topDown 1944 223 :=
  leaf [.E,.I,.U,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_36 : Solves topDown 52488 871 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_765 : Solves topDown 157464 18367 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2952 : Solves topDown 157464 70855 :=
  leaf [.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5139 : Solves topDown 157464 123343 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_765 : Solves topDown 52488 18367 :=
  split n6561_765 n6561_2952 n6561_5139

private theorem n2187_1494 : Solves topDown 52488 35863 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_36 : Solves topDown 17496 871 :=
  split n2187_36 n2187_765 n2187_1494

private theorem n2187_279 : Solves topDown 52488 6703 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1008 : Solves topDown 52488 24199 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n2187_1737 : Solves topDown 52488 41695 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_279 : Solves topDown 17496 6703 :=
  split n2187_279 n2187_1008 n2187_1737

private theorem n2187_522 : Solves topDown 52488 12535 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n2187_1251 : Solves topDown 52488 30031 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1980 : Solves topDown 52488 47527 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_522 : Solves topDown 17496 12535 :=
  split n2187_522 n2187_1251 n2187_1980

private theorem n243_36 : Solves topDown 5832 871 :=
  split n729_36 n729_279 n729_522

private theorem n729_117 : Solves topDown 17496 2815 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_360 : Solves topDown 52488 8647 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1089 : Solves topDown 157464 26143 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3276 : Solves topDown 157464 78631 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n6561_5463 : Solves topDown 157464 131119 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1089 : Solves topDown 52488 26143 :=
  split n6561_1089 n6561_3276 n6561_5463

private theorem n2187_1818 : Solves topDown 52488 43639 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_360 : Solves topDown 17496 8647 :=
  split n2187_360 n2187_1089 n2187_1818

private theorem n729_603 : Solves topDown 17496 14479 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_117 : Solves topDown 5832 2815 :=
  split n729_117 n729_360 n729_603

private theorem n2187_198 : Solves topDown 52488 4759 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_927 : Solves topDown 52488 22255 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1656 : Solves topDown 52488 39751 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_198 : Solves topDown 17496 4759 :=
  split n2187_198 n2187_927 n2187_1656

private theorem n2187_441 : Solves topDown 52488 10591 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1170 : Solves topDown 52488 28087 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1899 : Solves topDown 52488 45583 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_441 : Solves topDown 17496 10591 :=
  split n2187_441 n2187_1170 n2187_1899

private theorem n729_684 : Solves topDown 17496 16423 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n243_198 : Solves topDown 5832 4759 :=
  split n729_198 n729_441 n729_684

private theorem n81_36 : Solves topDown 1944 871 :=
  split n243_36 n243_117 n243_198

private theorem n729_63 : Solves topDown 17496 1519 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n2187_306 : Solves topDown 52488 7351 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1035 : Solves topDown 52488 24847 :=
  leaf [.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1764 : Solves topDown 52488 42343 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_306 : Solves topDown 17496 7351 :=
  split n2187_306 n2187_1035 n2187_1764

private theorem n2187_549 : Solves topDown 52488 13183 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1278 : Solves topDown 52488 30679 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_2007 : Solves topDown 52488 48175 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_549 : Solves topDown 17496 13183 :=
  split n2187_549 n2187_1278 n2187_2007

private theorem n243_63 : Solves topDown 5832 1519 :=
  split n729_63 n729_306 n729_549

private theorem n19683_144 : Solves topDown 472392 3463 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_6705 : Solves topDown 472392 160927 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n19683_13266 : Solves topDown 472392 318391 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_144 : Solves topDown 157464 3463 :=
  split n19683_144 n19683_6705 n19683_13266

private theorem n6561_2331 : Solves topDown 157464 55951 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4518 : Solves topDown 157464 108439 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_144 : Solves topDown 52488 3463 :=
  split n6561_144 n6561_2331 n6561_4518

private theorem n2187_873 : Solves topDown 52488 20959 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1602 : Solves topDown 52488 38455 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_144 : Solves topDown 17496 3463 :=
  split n2187_144 n2187_873 n2187_1602

private theorem n2187_387 : Solves topDown 52488 9295 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n2187_1116 : Solves topDown 52488 26791 :=
  leaf [.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_1845 : Solves topDown 52488 44287 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_387 : Solves topDown 17496 9295 :=
  split n2187_387 n2187_1116 n2187_1845

private theorem n2187_630 : Solves topDown 52488 15127 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1359 : Solves topDown 52488 32623 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2088 : Solves topDown 52488 50119 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_630 : Solves topDown 17496 15127 :=
  split n2187_630 n2187_1359 n2187_2088

private theorem n243_144 : Solves topDown 5832 3463 :=
  split n729_144 n729_387 n729_630

private theorem n243_225 : Solves topDown 5832 5407 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_63 : Solves topDown 1944 1519 :=
  split n243_63 n243_144 n243_225

private theorem n27_9 : Solves topDown 648 223 :=
  split n81_9 n81_36 n81_63

private theorem n729_18 : Solves topDown 17496 439 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_261 : Solves topDown 52488 6271 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_990 : Solves topDown 52488 23767 :=
  leaf [.E,.I,.U,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1719 : Solves topDown 52488 41263 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_261 : Solves topDown 17496 6271 :=
  split n2187_261 n2187_990 n2187_1719

private theorem n729_504 : Solves topDown 17496 12103 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_18 : Solves topDown 5832 439 :=
  split n729_18 n729_261 n729_504

private theorem n243_99 : Solves topDown 5832 2383 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_180 : Solves topDown 5832 4327 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_18 : Solves topDown 1944 439 :=
  split n243_18 n243_99 n243_180

private theorem n243_45 : Solves topDown 5832 1087 :=
  leaf [.E,.I,.U,.O,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_126 : Solves topDown 17496 3031 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_369 : Solves topDown 52488 8863 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_1098 : Solves topDown 157464 26359 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n19683_3285 : Solves topDown 472392 78847 :=
  leaf [.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n19683_9846 : Solves topDown 472392 236311 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_16407 : Solves topDown 472392 393775 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3285 : Solves topDown 157464 78847 :=
  split n19683_3285 n19683_9846 n19683_16407

private theorem n6561_5472 : Solves topDown 157464 131335 :=
  leaf [.E,.I,.U,.O,.E,.E,.Z,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1098 : Solves topDown 52488 26359 :=
  split n6561_1098 n6561_3285 n6561_5472

private theorem n2187_1827 : Solves topDown 52488 43855 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_369 : Solves topDown 17496 8863 :=
  split n2187_369 n2187_1098 n2187_1827

private theorem n729_612 : Solves topDown 17496 14695 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_126 : Solves topDown 5832 3031 :=
  split n729_126 n729_369 n729_612

private theorem n729_207 : Solves topDown 17496 4975 :=
  leaf [.E,.I,.U,.O,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_450 : Solves topDown 52488 10807 :=
  leaf [.E,.I,.U,.O,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1179 : Solves topDown 52488 28303 :=
  leaf [.E,.I,.U,.O,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1908 : Solves topDown 52488 45799 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_450 : Solves topDown 17496 10807 :=
  split n2187_450 n2187_1179 n2187_1908

private theorem n729_693 : Solves topDown 17496 16639 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_207 : Solves topDown 5832 4975 :=
  split n729_207 n729_450 n729_693

private theorem n81_45 : Solves topDown 1944 1087 :=
  split n243_45 n243_126 n243_207

private theorem n2187_72 : Solves topDown 52488 1735 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_801 : Solves topDown 52488 19231 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1530 : Solves topDown 52488 36727 :=
  leaf [.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_72 : Solves topDown 17496 1735 :=
  split n2187_72 n2187_801 n2187_1530

private theorem n729_315 : Solves topDown 17496 7567 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_558 : Solves topDown 17496 13399 :=
  leaf [.E,.I,.U,.O,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_72 : Solves topDown 5832 1735 :=
  split n729_72 n729_315 n729_558

private theorem n729_153 : Solves topDown 17496 3679 :=
  leaf [.E,.I,.U,.O,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_396 : Solves topDown 157464 9511 :=
  leaf [.E,.I,.U,.O,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_2583 : Solves topDown 157464 61999 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4770 : Solves topDown 157464 114487 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_396 : Solves topDown 52488 9511 :=
  split n6561_396 n6561_2583 n6561_4770

private theorem n2187_1125 : Solves topDown 52488 27007 :=
  leaf [.E,.I,.U,.E,.I,.E,.I,.I,.Z,.H,.I,.I] (by decide +kernel)

private theorem n2187_1854 : Solves topDown 52488 44503 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_396 : Solves topDown 17496 9511 :=
  split n2187_396 n2187_1125 n2187_1854

private theorem n729_639 : Solves topDown 17496 15343 :=
  leaf [.E,.I,.U,.E,.I,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_153 : Solves topDown 5832 3679 :=
  split n729_153 n729_396 n729_639

private theorem n729_234 : Solves topDown 17496 5623 :=
  leaf [.E,.I,.U,.O,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_477 : Solves topDown 17496 11455 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_720 : Solves topDown 17496 17287 :=
  leaf [.E,.I,.U,.E,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n243_234 : Solves topDown 5832 5623 :=
  split n729_234 n729_477 n729_720

private theorem n81_72 : Solves topDown 1944 1735 :=
  split n243_72 n243_153 n243_234

private theorem n27_18 : Solves topDown 648 439 :=
  split n81_18 n81_45 n81_72

private theorem n9_0 : Solves topDown 216 7 :=
  split n27_0 n27_9 n27_18

private theorem n243_3 : Solves topDown 5832 79 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_84 : Solves topDown 17496 2023 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_327 : Solves topDown 17496 7855 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n729_570 : Solves topDown 17496 13687 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_84 : Solves topDown 5832 2023 :=
  split n729_84 n729_327 n729_570

private theorem n729_165 : Solves topDown 17496 3967 :=
  leaf [.E,.I,.U,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_408 : Solves topDown 17496 9799 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_651 : Solves topDown 17496 15631 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_165 : Solves topDown 5832 3967 :=
  split n729_165 n729_408 n729_651

private theorem n81_3 : Solves topDown 1944 79 :=
  split n243_3 n243_84 n243_165

private theorem n2187_30 : Solves topDown 52488 727 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_759 : Solves topDown 157464 18223 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.Z,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2946 : Solves topDown 157464 70711 :=
  leaf [.E,.I,.U,.E,.I,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_5133 : Solves topDown 157464 123199 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_759 : Solves topDown 52488 18223 :=
  split n6561_759 n6561_2946 n6561_5133

private theorem n2187_1488 : Solves topDown 52488 35719 :=
  leaf [.E,.I,.U,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_30 : Solves topDown 17496 727 :=
  split n2187_30 n2187_759 n2187_1488

private theorem n2187_273 : Solves topDown 52488 6559 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1002 : Solves topDown 52488 24055 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1731 : Solves topDown 52488 41551 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_273 : Solves topDown 17496 6559 :=
  split n2187_273 n2187_1002 n2187_1731

private theorem n2187_516 : Solves topDown 52488 12391 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1245 : Solves topDown 52488 29887 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1974 : Solves topDown 157464 47383 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4161 : Solves topDown 157464 99871 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n6561_6348 : Solves topDown 157464 152359 :=
  leaf [.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1974 : Solves topDown 52488 47383 :=
  split n6561_1974 n6561_4161 n6561_6348

private theorem n729_516 : Solves topDown 17496 12391 :=
  split n2187_516 n2187_1245 n2187_1974

private theorem n243_30 : Solves topDown 5832 727 :=
  split n729_30 n729_273 n729_516

private theorem n729_111 : Solves topDown 17496 2671 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_354 : Solves topDown 17496 8503 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_597 : Solves topDown 17496 14335 :=
  leaf [.E,.I,.U,.E,.I,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_111 : Solves topDown 5832 2671 :=
  split n729_111 n729_354 n729_597

private theorem n243_192 : Solves topDown 5832 4615 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_30 : Solves topDown 1944 727 :=
  split n243_30 n243_111 n243_192

private theorem n243_57 : Solves topDown 5832 1375 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_138 : Solves topDown 157464 3319 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2325 : Solves topDown 157464 55807 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4512 : Solves topDown 157464 108295 :=
  leaf [.E,.I,.U,.E,.I,.I,.E,.I,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_138 : Solves topDown 52488 3319 :=
  split n6561_138 n6561_2325 n6561_4512

private theorem n2187_867 : Solves topDown 52488 20815 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1596 : Solves topDown 52488 38311 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_138 : Solves topDown 17496 3319 :=
  split n2187_138 n2187_867 n2187_1596

private theorem n729_381 : Solves topDown 17496 9151 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_624 : Solves topDown 17496 14983 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_138 : Solves topDown 5832 3319 :=
  split n729_138 n729_381 n729_624

private theorem n2187_219 : Solves topDown 52488 5263 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_948 : Solves topDown 157464 22759 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3135 : Solves topDown 157464 75247 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5322 : Solves topDown 157464 127735 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_948 : Solves topDown 52488 22759 :=
  split n6561_948 n6561_3135 n6561_5322

private theorem n2187_1677 : Solves topDown 52488 40255 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_219 : Solves topDown 17496 5263 :=
  split n2187_219 n2187_948 n2187_1677

private theorem n2187_462 : Solves topDown 52488 11095 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1191 : Solves topDown 52488 28591 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1920 : Solves topDown 52488 46087 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_462 : Solves topDown 17496 11095 :=
  split n2187_462 n2187_1191 n2187_1920

private theorem n729_705 : Solves topDown 17496 16927 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_219 : Solves topDown 5832 5263 :=
  split n729_219 n729_462 n729_705

private theorem n81_57 : Solves topDown 1944 1375 :=
  split n243_57 n243_138 n243_219

private theorem n27_3 : Solves topDown 648 79 :=
  split n81_3 n81_30 n81_57

private theorem n729_12 : Solves topDown 17496 295 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_255 : Solves topDown 17496 6127 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_498 : Solves topDown 17496 11959 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_12 : Solves topDown 5832 295 :=
  split n729_12 n729_255 n729_498

private theorem n2187_93 : Solves topDown 52488 2239 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_822 : Solves topDown 52488 19735 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1551 : Solves topDown 52488 37231 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_93 : Solves topDown 17496 2239 :=
  split n2187_93 n2187_822 n2187_1551

private theorem n729_336 : Solves topDown 17496 8071 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_579 : Solves topDown 17496 13903 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_93 : Solves topDown 5832 2239 :=
  split n729_93 n729_336 n729_579

private theorem n2187_174 : Solves topDown 52488 4183 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n2187_903 : Solves topDown 52488 21679 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n2187_1632 : Solves topDown 52488 39175 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_174 : Solves topDown 17496 4183 :=
  split n2187_174 n2187_903 n2187_1632

private theorem n2187_417 : Solves topDown 52488 10015 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1146 : Solves topDown 52488 27511 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n2187_1875 : Solves topDown 52488 45007 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_417 : Solves topDown 17496 10015 :=
  split n2187_417 n2187_1146 n2187_1875

private theorem n2187_660 : Solves topDown 52488 15847 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_1389 : Solves topDown 157464 33343 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3576 : Solves topDown 157464 85831 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5763 : Solves topDown 157464 138319 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.I,.E,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_1389 : Solves topDown 52488 33343 :=
  split n6561_1389 n6561_3576 n6561_5763

private theorem n6561_2118 : Solves topDown 157464 50839 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_4305 : Solves topDown 157464 103327 :=
  leaf [.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6492 : Solves topDown 157464 155815 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2118 : Solves topDown 52488 50839 :=
  split n6561_2118 n6561_4305 n6561_6492

private theorem n729_660 : Solves topDown 17496 15847 :=
  split n2187_660 n2187_1389 n2187_2118

private theorem n243_174 : Solves topDown 5832 4183 :=
  split n729_174 n729_417 n729_660

private theorem n81_12 : Solves topDown 1944 295 :=
  split n243_12 n243_93 n243_174

private theorem n243_39 : Solves topDown 5832 943 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_120 : Solves topDown 52488 2887 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n2187_849 : Solves topDown 52488 20383 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1578 : Solves topDown 52488 37879 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_120 : Solves topDown 17496 2887 :=
  split n2187_120 n2187_849 n2187_1578

private theorem n2187_363 : Solves topDown 52488 8719 :=
  leaf [.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1092 : Solves topDown 52488 26215 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1821 : Solves topDown 52488 43711 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_363 : Solves topDown 17496 8719 :=
  split n2187_363 n2187_1092 n2187_1821

private theorem n729_606 : Solves topDown 17496 14551 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_120 : Solves topDown 5832 2887 :=
  split n729_120 n729_363 n729_606

private theorem n2187_201 : Solves topDown 52488 4831 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_930 : Solves topDown 52488 22327 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1659 : Solves topDown 52488 39823 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_201 : Solves topDown 17496 4831 :=
  split n2187_201 n2187_930 n2187_1659

private theorem n2187_444 : Solves topDown 52488 10663 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1173 : Solves topDown 52488 28159 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1902 : Solves topDown 52488 45655 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_444 : Solves topDown 17496 10663 :=
  split n2187_444 n2187_1173 n2187_1902

private theorem n729_687 : Solves topDown 17496 16495 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_201 : Solves topDown 5832 4831 :=
  split n729_201 n729_444 n729_687

private theorem n81_39 : Solves topDown 1944 943 :=
  split n243_39 n243_120 n243_201

private theorem n729_66 : Solves topDown 17496 1591 :=
  leaf [.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_309 : Solves topDown 17496 7423 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_552 : Solves topDown 17496 13255 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_66 : Solves topDown 5832 1591 :=
  split n729_66 n729_309 n729_552

private theorem n729_147 : Solves topDown 17496 3535 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_390 : Solves topDown 17496 9367 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_633 : Solves topDown 17496 15199 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_147 : Solves topDown 5832 3535 :=
  split n729_147 n729_390 n729_633

private theorem n729_228 : Solves topDown 17496 5479 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_471 : Solves topDown 472392 11311 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_7032 : Solves topDown 472392 168775 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n19683_13593 : Solves topDown 472392 326239 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_471 : Solves topDown 157464 11311 :=
  split n19683_471 n19683_7032 n19683_13593

private theorem n6561_2658 : Solves topDown 157464 63799 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4845 : Solves topDown 157464 116287 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n2187_471 : Solves topDown 52488 11311 :=
  split n6561_471 n6561_2658 n6561_4845

private theorem n6561_1200 : Solves topDown 157464 28807 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3387 : Solves topDown 157464 81295 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n19683_5574 : Solves topDown 472392 133783 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n19683_12135 : Solves topDown 472392 291247 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n19683_18696 : Solves topDown 472392 448711 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n6561_5574 : Solves topDown 157464 133783 :=
  split n19683_5574 n19683_12135 n19683_18696

private theorem n2187_1200 : Solves topDown 52488 28807 :=
  split n6561_1200 n6561_3387 n6561_5574

private theorem n6561_1929 : Solves topDown 157464 46303 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_4116 : Solves topDown 157464 98791 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_6303 : Solves topDown 157464 151279 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1929 : Solves topDown 52488 46303 :=
  split n6561_1929 n6561_4116 n6561_6303

private theorem n729_471 : Solves topDown 17496 11311 :=
  split n2187_471 n2187_1200 n2187_1929

private theorem n729_714 : Solves topDown 17496 17143 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_228 : Solves topDown 5832 5479 :=
  split n729_228 n729_471 n729_714

private theorem n81_66 : Solves topDown 1944 1591 :=
  split n243_66 n243_147 n243_228

private theorem n27_12 : Solves topDown 648 295 :=
  split n81_12 n81_39 n81_66

private theorem n2187_21 : Solves topDown 52488 511 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_750 : Solves topDown 52488 18007 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1479 : Solves topDown 52488 35503 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n729_21 : Solves topDown 17496 511 :=
  split n2187_21 n2187_750 n2187_1479

private theorem n6561_264 : Solves topDown 157464 6343 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.U,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n6561_2451 : Solves topDown 157464 58831 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4638 : Solves topDown 157464 111319 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_264 : Solves topDown 52488 6343 :=
  split n6561_264 n6561_2451 n6561_4638

private theorem n2187_993 : Solves topDown 52488 23839 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1722 : Solves topDown 157464 41335 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3909 : Solves topDown 157464 93823 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_6096 : Solves topDown 157464 146311 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.U,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n2187_1722 : Solves topDown 52488 41335 :=
  split n6561_1722 n6561_3909 n6561_6096

private theorem n729_264 : Solves topDown 17496 6343 :=
  split n2187_264 n2187_993 n2187_1722

private theorem n729_507 : Solves topDown 17496 12175 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_21 : Solves topDown 5832 511 :=
  split n729_21 n729_264 n729_507

private theorem n243_102 : Solves topDown 5832 2455 :=
  leaf [.E,.I,.U,.E,.I,.Z,.H,.H] (by decide +kernel)

private theorem n2187_183 : Solves topDown 52488 4399 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_912 : Solves topDown 52488 21895 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1641 : Solves topDown 52488 39391 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_183 : Solves topDown 17496 4399 :=
  split n2187_183 n2187_912 n2187_1641

private theorem n729_426 : Solves topDown 17496 10231 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_669 : Solves topDown 52488 16063 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1398 : Solves topDown 52488 33559 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.U,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2127 : Solves topDown 52488 51055 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_669 : Solves topDown 17496 16063 :=
  split n2187_669 n2187_1398 n2187_2127

private theorem n243_183 : Solves topDown 5832 4399 :=
  split n729_183 n729_426 n729_669

private theorem n81_21 : Solves topDown 1944 511 :=
  split n243_21 n243_102 n243_183

private theorem n2187_48 : Solves topDown 52488 1159 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_777 : Solves topDown 52488 18655 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1506 : Solves topDown 52488 36151 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_48 : Solves topDown 17496 1159 :=
  split n2187_48 n2187_777 n2187_1506

private theorem n2187_291 : Solves topDown 52488 6991 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1020 : Solves topDown 52488 24487 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1749 : Solves topDown 52488 41983 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.U,.O,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_291 : Solves topDown 17496 6991 :=
  split n2187_291 n2187_1020 n2187_1749

private theorem n729_534 : Solves topDown 17496 12823 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n243_48 : Solves topDown 5832 1159 :=
  split n729_48 n729_291 n729_534

private theorem n243_129 : Solves topDown 5832 3103 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_210 : Solves topDown 17496 5047 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_453 : Solves topDown 17496 10879 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_696 : Solves topDown 52488 16711 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1425 : Solves topDown 52488 34207 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2154 : Solves topDown 52488 51703 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_696 : Solves topDown 17496 16711 :=
  split n2187_696 n2187_1425 n2187_2154

private theorem n243_210 : Solves topDown 5832 5047 :=
  split n729_210 n729_453 n729_696

private theorem n81_48 : Solves topDown 1944 1159 :=
  split n243_48 n243_129 n243_210

private theorem n729_75 : Solves topDown 17496 1807 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.I,.E,.I,.I] (by decide +kernel)

private theorem n729_318 : Solves topDown 17496 7639 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_561 : Solves topDown 17496 13471 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_75 : Solves topDown 5832 1807 :=
  split n729_75 n729_318 n729_561

private theorem n729_156 : Solves topDown 17496 3751 :=
  leaf [.E,.I,.U,.E,.I,.I,.Z,.H,.I] (by decide +kernel)

private theorem n729_399 : Solves topDown 17496 9583 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_642 : Solves topDown 17496 15415 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_156 : Solves topDown 5832 3751 :=
  split n729_156 n729_399 n729_642

private theorem n243_237 : Solves topDown 5832 5695 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n81_75 : Solves topDown 1944 1807 :=
  split n243_75 n243_156 n243_237

private theorem n27_21 : Solves topDown 648 511 :=
  split n81_21 n81_48 n81_75

private theorem n9_3 : Solves topDown 216 79 :=
  split n27_3 n27_12 n27_21

private theorem n729_6 : Solves topDown 17496 151 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_249 : Solves topDown 17496 5983 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n729_492 : Solves topDown 17496 11815 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.I] (by decide +kernel)

private theorem n243_6 : Solves topDown 5832 151 :=
  split n729_6 n729_249 n729_492

private theorem n2187_87 : Solves topDown 52488 2095 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_816 : Solves topDown 52488 19591 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_1545 : Solves topDown 52488 37087 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_87 : Solves topDown 17496 2095 :=
  split n2187_87 n2187_816 n2187_1545

private theorem n2187_330 : Solves topDown 52488 7927 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_1059 : Solves topDown 52488 25423 :=
  leaf [.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1788 : Solves topDown 52488 42919 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n729_330 : Solves topDown 17496 7927 :=
  split n2187_330 n2187_1059 n2187_1788

private theorem n2187_573 : Solves topDown 52488 13759 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1302 : Solves topDown 52488 31255 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_2031 : Solves topDown 52488 48751 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_573 : Solves topDown 17496 13759 :=
  split n2187_573 n2187_1302 n2187_2031

private theorem n243_87 : Solves topDown 5832 2095 :=
  split n729_87 n729_330 n729_573

private theorem n729_168 : Solves topDown 17496 4039 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_411 : Solves topDown 52488 9871 :=
  leaf [.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1140 : Solves topDown 52488 27367 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.I] (by decide +kernel)

private theorem n2187_1869 : Solves topDown 52488 44863 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_411 : Solves topDown 17496 9871 :=
  split n2187_411 n2187_1140 n2187_1869

private theorem n729_654 : Solves topDown 17496 15703 :=
  leaf [.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_168 : Solves topDown 5832 4039 :=
  split n729_168 n729_411 n729_654

private theorem n81_6 : Solves topDown 1944 151 :=
  split n243_6 n243_87 n243_168

private theorem n243_33 : Solves topDown 5832 799 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_114 : Solves topDown 52488 2743 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_843 : Solves topDown 52488 20239 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1572 : Solves topDown 52488 37735 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_114 : Solves topDown 17496 2743 :=
  split n2187_114 n2187_843 n2187_1572

private theorem n729_357 : Solves topDown 17496 8575 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_600 : Solves topDown 157464 14407 :=
  leaf [.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2787 : Solves topDown 157464 66895 :=
  leaf [.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4974 : Solves topDown 157464 119383 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_600 : Solves topDown 52488 14407 :=
  split n6561_600 n6561_2787 n6561_4974

private theorem n2187_1329 : Solves topDown 52488 31903 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2058 : Solves topDown 157464 49399 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n19683_4245 : Solves topDown 472392 101887 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I] (by decide +kernel)

private theorem n19683_10806 : Solves topDown 472392 259351 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_17367 : Solves topDown 472392 416815 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4245 : Solves topDown 157464 101887 :=
  split n19683_4245 n19683_10806 n19683_17367

private theorem n6561_6432 : Solves topDown 157464 154375 :=
  leaf [.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_2058 : Solves topDown 52488 49399 :=
  split n6561_2058 n6561_4245 n6561_6432

private theorem n729_600 : Solves topDown 17496 14407 :=
  split n2187_600 n2187_1329 n2187_2058

private theorem n243_114 : Solves topDown 5832 2743 :=
  split n729_114 n729_357 n729_600

private theorem n243_195 : Solves topDown 5832 4687 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.Z,.H,.I,.I] (by decide +kernel)

private theorem n81_33 : Solves topDown 1944 799 :=
  split n243_33 n243_114 n243_195

private theorem n729_60 : Solves topDown 17496 1447 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n729_303 : Solves topDown 17496 7279 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_546 : Solves topDown 52488 13111 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1275 : Solves topDown 52488 30607 :=
  leaf [.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_2004 : Solves topDown 52488 48103 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_546 : Solves topDown 17496 13111 :=
  split n2187_546 n2187_1275 n2187_2004

private theorem n243_60 : Solves topDown 5832 1447 :=
  split n729_60 n729_303 n729_546

private theorem n729_141 : Solves topDown 17496 3391 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n2187_384 : Solves topDown 52488 9223 :=
  leaf [.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1113 : Solves topDown 52488 26719 :=
  leaf [.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1842 : Solves topDown 52488 44215 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_384 : Solves topDown 17496 9223 :=
  split n2187_384 n2187_1113 n2187_1842

private theorem n2187_627 : Solves topDown 52488 15055 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1356 : Solves topDown 52488 32551 :=
  leaf [.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2085 : Solves topDown 52488 50047 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_627 : Solves topDown 17496 15055 :=
  split n2187_627 n2187_1356 n2187_2085

private theorem n243_141 : Solves topDown 5832 3391 :=
  split n729_141 n729_384 n729_627

private theorem n2187_222 : Solves topDown 52488 5335 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_951 : Solves topDown 52488 22831 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1680 : Solves topDown 52488 40327 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_222 : Solves topDown 17496 5335 :=
  split n2187_222 n2187_951 n2187_1680

private theorem n2187_465 : Solves topDown 52488 11167 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1194 : Solves topDown 157464 28663 :=
  leaf [.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3381 : Solves topDown 157464 81151 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5568 : Solves topDown 157464 133639 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1194 : Solves topDown 52488 28663 :=
  split n6561_1194 n6561_3381 n6561_5568

private theorem n2187_1923 : Solves topDown 52488 46159 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_465 : Solves topDown 17496 11167 :=
  split n2187_465 n2187_1194 n2187_1923

private theorem n2187_708 : Solves topDown 52488 16999 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1437 : Solves topDown 52488 34495 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2166 : Solves topDown 52488 51991 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_708 : Solves topDown 17496 16999 :=
  split n2187_708 n2187_1437 n2187_2166

private theorem n243_222 : Solves topDown 5832 5335 :=
  split n729_222 n729_465 n729_708

private theorem n81_60 : Solves topDown 1944 1447 :=
  split n243_60 n243_141 n243_222

private theorem n27_6 : Solves topDown 648 151 :=
  split n81_6 n81_33 n81_60

private theorem n243_15 : Solves topDown 5832 367 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_96 : Solves topDown 17496 2311 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_339 : Solves topDown 17496 8143 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_582 : Solves topDown 52488 13975 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_1311 : Solves topDown 52488 31471 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_2040 : Solves topDown 52488 48967 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_582 : Solves topDown 17496 13975 :=
  split n2187_582 n2187_1311 n2187_2040

private theorem n243_96 : Solves topDown 5832 2311 :=
  split n729_96 n729_339 n729_582

private theorem n729_177 : Solves topDown 17496 4255 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_420 : Solves topDown 17496 10087 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_663 : Solves topDown 17496 15919 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_177 : Solves topDown 5832 4255 :=
  split n729_177 n729_420 n729_663

private theorem n81_15 : Solves topDown 1944 367 :=
  split n243_15 n243_96 n243_177

private theorem n729_42 : Solves topDown 17496 1015 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_285 : Solves topDown 17496 6847 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_528 : Solves topDown 52488 12679 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1257 : Solves topDown 52488 30175 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1986 : Solves topDown 52488 47671 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_528 : Solves topDown 17496 12679 :=
  split n2187_528 n2187_1257 n2187_1986

private theorem n243_42 : Solves topDown 5832 1015 :=
  split n729_42 n729_285 n729_528

private theorem n243_123 : Solves topDown 5832 2959 :=
  leaf [.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n2187_204 : Solves topDown 52488 4903 :=
  leaf [.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_933 : Solves topDown 52488 22399 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1662 : Solves topDown 52488 39895 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_204 : Solves topDown 17496 4903 :=
  split n2187_204 n2187_933 n2187_1662

private theorem n729_447 : Solves topDown 17496 10735 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_690 : Solves topDown 52488 16567 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1419 : Solves topDown 52488 34063 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2148 : Solves topDown 52488 51559 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.Z,.H,.H] (by decide +kernel)

private theorem n729_690 : Solves topDown 17496 16567 :=
  split n2187_690 n2187_1419 n2187_2148

private theorem n243_204 : Solves topDown 5832 4903 :=
  split n729_204 n729_447 n729_690

private theorem n81_42 : Solves topDown 1944 1015 :=
  split n243_42 n243_123 n243_204

private theorem n729_69 : Solves topDown 17496 1663 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_312 : Solves topDown 52488 7495 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1041 : Solves topDown 52488 24991 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1770 : Solves topDown 52488 42487 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.I,.I] (by decide +kernel)

private theorem n729_312 : Solves topDown 17496 7495 :=
  split n2187_312 n2187_1041 n2187_1770

private theorem n729_555 : Solves topDown 17496 13327 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_69 : Solves topDown 5832 1663 :=
  split n729_69 n729_312 n729_555

private theorem n729_150 : Solves topDown 17496 3607 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_393 : Solves topDown 17496 9439 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_636 : Solves topDown 17496 15271 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_150 : Solves topDown 5832 3607 :=
  split n729_150 n729_393 n729_636

private theorem n2187_231 : Solves topDown 52488 5551 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_960 : Solves topDown 52488 23047 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1689 : Solves topDown 52488 40543 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_231 : Solves topDown 17496 5551 :=
  split n2187_231 n2187_960 n2187_1689

private theorem n729_474 : Solves topDown 17496 11383 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_717 : Solves topDown 52488 17215 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1446 : Solves topDown 52488 34711 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_2175 : Solves topDown 52488 52207 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_717 : Solves topDown 17496 17215 :=
  split n2187_717 n2187_1446 n2187_2175

private theorem n243_231 : Solves topDown 5832 5551 :=
  split n729_231 n729_474 n729_717

private theorem n81_69 : Solves topDown 1944 1663 :=
  split n243_69 n243_150 n243_231

private theorem n27_15 : Solves topDown 648 367 :=
  split n81_15 n81_42 n81_69

private theorem n243_24 : Solves topDown 5832 583 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_105 : Solves topDown 17496 2527 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_348 : Solves topDown 52488 8359 :=
  leaf [.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n2187_1077 : Solves topDown 52488 25855 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1806 : Solves topDown 52488 43351 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_348 : Solves topDown 17496 8359 :=
  split n2187_348 n2187_1077 n2187_1806

private theorem n729_591 : Solves topDown 17496 14191 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_105 : Solves topDown 5832 2527 :=
  split n729_105 n729_348 n729_591

private theorem n729_186 : Solves topDown 17496 4471 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_429 : Solves topDown 52488 10303 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1158 : Solves topDown 52488 27799 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1887 : Solves topDown 157464 45295 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_4074 : Solves topDown 157464 97783 :=
  leaf [.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n6561_6261 : Solves topDown 157464 150271 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n2187_1887 : Solves topDown 52488 45295 :=
  split n6561_1887 n6561_4074 n6561_6261

private theorem n729_429 : Solves topDown 17496 10303 :=
  split n2187_429 n2187_1158 n2187_1887

private theorem n2187_672 : Solves topDown 52488 16135 :=
  leaf [.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1401 : Solves topDown 52488 33631 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_2130 : Solves topDown 52488 51127 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_672 : Solves topDown 17496 16135 :=
  split n2187_672 n2187_1401 n2187_2130

private theorem n243_186 : Solves topDown 5832 4471 :=
  split n729_186 n729_429 n729_672

private theorem n81_24 : Solves topDown 1944 583 :=
  split n243_24 n243_105 n243_186

private theorem n6561_51 : Solves topDown 157464 1231 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_2238 : Solves topDown 157464 53719 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4425 : Solves topDown 157464 106207 :=
  leaf [.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n2187_51 : Solves topDown 52488 1231 :=
  split n6561_51 n6561_2238 n6561_4425

private theorem n2187_780 : Solves topDown 52488 18727 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1509 : Solves topDown 52488 36223 :=
  leaf [.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n729_51 : Solves topDown 17496 1231 :=
  split n2187_51 n2187_780 n2187_1509

private theorem n729_294 : Solves topDown 17496 7063 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_537 : Solves topDown 17496 12895 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_51 : Solves topDown 5832 1231 :=
  split n729_51 n729_294 n729_537

private theorem n2187_132 : Solves topDown 52488 3175 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_861 : Solves topDown 52488 20671 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1590 : Solves topDown 52488 38167 :=
  leaf [.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n729_132 : Solves topDown 17496 3175 :=
  split n2187_132 n2187_861 n2187_1590

private theorem n729_375 : Solves topDown 17496 9007 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_618 : Solves topDown 157464 14839 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2805 : Solves topDown 157464 67327 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4992 : Solves topDown 157464 119815 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_618 : Solves topDown 52488 14839 :=
  split n6561_618 n6561_2805 n6561_4992

private theorem n6561_1347 : Solves topDown 157464 32335 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_3534 : Solves topDown 157464 84823 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n6561_5721 : Solves topDown 157464 137311 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1347 : Solves topDown 52488 32335 :=
  split n6561_1347 n6561_3534 n6561_5721

private theorem n2187_2076 : Solves topDown 52488 49831 :=
  leaf [.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n729_618 : Solves topDown 17496 14839 :=
  split n2187_618 n2187_1347 n2187_2076

private theorem n243_132 : Solves topDown 5832 3175 :=
  split n729_132 n729_375 n729_618

private theorem n729_213 : Solves topDown 17496 5119 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_456 : Solves topDown 17496 10951 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n2187_699 : Solves topDown 52488 16783 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1428 : Solves topDown 52488 34279 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2157 : Solves topDown 52488 51775 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_699 : Solves topDown 17496 16783 :=
  split n2187_699 n2187_1428 n2187_2157

private theorem n243_213 : Solves topDown 5832 5119 :=
  split n729_213 n729_456 n729_699

private theorem n81_51 : Solves topDown 1944 1231 :=
  split n243_51 n243_132 n243_213

private theorem n2187_78 : Solves topDown 52488 1879 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n6561_807 : Solves topDown 157464 19375 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n6561_2994 : Solves topDown 157464 71863 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n19683_5181 : Solves topDown 472392 124351 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_11742 : Solves topDown 472392 281815 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n19683_18303 : Solves topDown 472392 439279 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5181 : Solves topDown 157464 124351 :=
  split n19683_5181 n19683_11742 n19683_18303

private theorem n2187_807 : Solves topDown 52488 19375 :=
  split n6561_807 n6561_2994 n6561_5181

private theorem n2187_1536 : Solves topDown 52488 36871 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n729_78 : Solves topDown 17496 1879 :=
  split n2187_78 n2187_807 n2187_1536

private theorem n2187_321 : Solves topDown 52488 7711 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n2187_1050 : Solves topDown 52488 25207 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1779 : Solves topDown 52488 42703 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_321 : Solves topDown 17496 7711 :=
  split n2187_321 n2187_1050 n2187_1779

private theorem n729_564 : Solves topDown 17496 13543 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_78 : Solves topDown 5832 1879 :=
  split n729_78 n729_321 n729_564

private theorem n729_159 : Solves topDown 17496 3823 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_402 : Solves topDown 17496 9655 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H] (by decide +kernel)

private theorem n729_645 : Solves topDown 17496 15487 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_159 : Solves topDown 5832 3823 :=
  split n729_159 n729_402 n729_645

private theorem n729_240 : Solves topDown 17496 5767 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n729_483 : Solves topDown 17496 11599 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_726 : Solves topDown 17496 17431 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H] (by decide +kernel)

private theorem n243_240 : Solves topDown 5832 5767 :=
  split n729_240 n729_483 n729_726

private theorem n81_78 : Solves topDown 1944 1879 :=
  split n243_78 n243_159 n243_240

private theorem n27_24 : Solves topDown 648 583 :=
  split n81_24 n81_51 n81_78

private theorem n9_6 : Solves topDown 216 151 :=
  split n27_6 n27_15 n27_24

private theorem n3_0 : Solves topDown 72 7 :=
  split n9_0 n9_3 n9_6

private theorem n3_1 : Solves topDown 72 31 :=
  leaf [.E,.I,.I] (by decide +kernel)

private theorem n243_2 : Solves topDown 5832 55 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_83 : Solves topDown 52488 1999 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_812 : Solves topDown 52488 19495 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1541 : Solves topDown 52488 36991 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_83 : Solves topDown 17496 1999 :=
  split n2187_83 n2187_812 n2187_1541

private theorem n729_326 : Solves topDown 17496 7831 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_569 : Solves topDown 17496 13663 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_83 : Solves topDown 5832 1999 :=
  split n729_83 n729_326 n729_569

private theorem n729_164 : Solves topDown 17496 3943 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_407 : Solves topDown 17496 9775 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_650 : Solves topDown 52488 15607 :=
  leaf [.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1379 : Solves topDown 52488 33103 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2108 : Solves topDown 52488 50599 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_650 : Solves topDown 17496 15607 :=
  split n2187_650 n2187_1379 n2187_2108

private theorem n243_164 : Solves topDown 5832 3943 :=
  split n729_164 n729_407 n729_650

private theorem n81_2 : Solves topDown 1944 55 :=
  split n243_2 n243_83 n243_164

private theorem n243_29 : Solves topDown 5832 703 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_110 : Solves topDown 157464 2647 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_2297 : Solves topDown 157464 55135 :=
  leaf [.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4484 : Solves topDown 157464 107623 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_110 : Solves topDown 52488 2647 :=
  split n6561_110 n6561_2297 n6561_4484

private theorem n2187_839 : Solves topDown 52488 20143 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1568 : Solves topDown 52488 37639 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_110 : Solves topDown 17496 2647 :=
  split n2187_110 n2187_839 n2187_1568

private theorem n2187_353 : Solves topDown 52488 8479 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1082 : Solves topDown 52488 25975 :=
  leaf [.E,.I,.E,.I,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1811 : Solves topDown 52488 43471 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.I,.E,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_353 : Solves topDown 17496 8479 :=
  split n2187_353 n2187_1082 n2187_1811

private theorem n2187_596 : Solves topDown 52488 14311 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1325 : Solves topDown 52488 31807 :=
  leaf [.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2054 : Solves topDown 52488 49303 :=
  leaf [.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_596 : Solves topDown 17496 14311 :=
  split n2187_596 n2187_1325 n2187_2054

private theorem n243_110 : Solves topDown 5832 2647 :=
  split n729_110 n729_353 n729_596

private theorem n243_191 : Solves topDown 5832 4591 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_29 : Solves topDown 1944 703 :=
  split n243_29 n243_110 n243_191

private theorem n729_56 : Solves topDown 17496 1351 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_299 : Solves topDown 17496 7183 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_542 : Solves topDown 17496 13015 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_56 : Solves topDown 5832 1351 :=
  split n729_56 n729_299 n729_542

private theorem n2187_137 : Solves topDown 52488 3295 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_866 : Solves topDown 52488 20791 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1595 : Solves topDown 52488 38287 :=
  leaf [.E,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n729_137 : Solves topDown 17496 3295 :=
  split n2187_137 n2187_866 n2187_1595

private theorem n729_380 : Solves topDown 17496 9127 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_623 : Solves topDown 52488 14959 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1352 : Solves topDown 52488 32455 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2081 : Solves topDown 52488 49951 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_623 : Solves topDown 17496 14959 :=
  split n2187_623 n2187_1352 n2187_2081

private theorem n243_137 : Solves topDown 5832 3295 :=
  split n729_137 n729_380 n729_623

private theorem n2187_218 : Solves topDown 52488 5239 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_947 : Solves topDown 52488 22735 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1676 : Solves topDown 52488 40231 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.I,.I] (by decide +kernel)

private theorem n729_218 : Solves topDown 17496 5239 :=
  split n2187_218 n2187_947 n2187_1676

private theorem n729_461 : Solves topDown 17496 11071 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_704 : Solves topDown 17496 16903 :=
  leaf [.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_218 : Solves topDown 5832 5239 :=
  split n729_218 n729_461 n729_704

private theorem n81_56 : Solves topDown 1944 1351 :=
  split n243_56 n243_137 n243_218

private theorem n27_2 : Solves topDown 648 55 :=
  split n81_2 n81_29 n81_56

private theorem n81_11 : Solves topDown 1944 271 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_38 : Solves topDown 17496 919 :=
  leaf [.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.I] (by decide +kernel)

private theorem n2187_281 : Solves topDown 52488 6751 :=
  leaf [.E,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1010 : Solves topDown 52488 24247 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.I,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1739 : Solves topDown 52488 41743 :=
  leaf [.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_281 : Solves topDown 17496 6751 :=
  split n2187_281 n2187_1010 n2187_1739

private theorem n729_524 : Solves topDown 17496 12583 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_38 : Solves topDown 5832 919 :=
  split n729_38 n729_281 n729_524

private theorem n729_119 : Solves topDown 17496 2863 :=
  leaf [.E,.I,.E,.I,.E,.I,.Z,.H,.H] (by decide +kernel)

private theorem n729_362 : Solves topDown 17496 8695 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I,.E,.Z,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_605 : Solves topDown 17496 14527 :=
  leaf [.E,.E,.E,.Z,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_119 : Solves topDown 5832 2863 :=
  split n729_119 n729_362 n729_605

private theorem n243_200 : Solves topDown 5832 4807 :=
  leaf [.E,.I,.E,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n81_38 : Solves topDown 1944 919 :=
  split n243_38 n243_119 n243_200

private theorem n81_65 : Solves topDown 1944 1567 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n27_11 : Solves topDown 648 271 :=
  split n81_11 n81_38 n81_65

private theorem n2187_20 : Solves topDown 52488 487 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_749 : Solves topDown 52488 17983 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1478 : Solves topDown 52488 35479 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_20 : Solves topDown 17496 487 :=
  split n2187_20 n2187_749 n2187_1478

private theorem n2187_263 : Solves topDown 52488 6319 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_992 : Solves topDown 52488 23815 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1721 : Solves topDown 52488 41311 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_263 : Solves topDown 17496 6319 :=
  split n2187_263 n2187_992 n2187_1721

private theorem n729_506 : Solves topDown 17496 12151 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_20 : Solves topDown 5832 487 :=
  split n729_20 n729_263 n729_506

private theorem n2187_101 : Solves topDown 52488 2431 :=
  leaf [.E,.I,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_830 : Solves topDown 52488 19927 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1559 : Solves topDown 52488 37423 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_101 : Solves topDown 17496 2431 :=
  split n2187_101 n2187_830 n2187_1559

private theorem n729_344 : Solves topDown 17496 8263 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_587 : Solves topDown 17496 14095 :=
  leaf [.E,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n243_101 : Solves topDown 5832 2431 :=
  split n729_101 n729_344 n729_587

private theorem n2187_182 : Solves topDown 52488 4375 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_911 : Solves topDown 52488 21871 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1640 : Solves topDown 52488 39367 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_182 : Solves topDown 17496 4375 :=
  split n2187_182 n2187_911 n2187_1640

private theorem n2187_425 : Solves topDown 52488 10207 :=
  leaf [.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1154 : Solves topDown 52488 27703 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1883 : Solves topDown 52488 45199 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_425 : Solves topDown 17496 10207 :=
  split n2187_425 n2187_1154 n2187_1883

private theorem n2187_668 : Solves topDown 52488 16039 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1397 : Solves topDown 52488 33535 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H] (by decide +kernel)

private theorem n2187_2126 : Solves topDown 52488 51031 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_668 : Solves topDown 17496 16039 :=
  split n2187_668 n2187_1397 n2187_2126

private theorem n243_182 : Solves topDown 5832 4375 :=
  split n729_182 n729_425 n729_668

private theorem n81_20 : Solves topDown 1944 487 :=
  split n243_20 n243_101 n243_182

private theorem n729_47 : Solves topDown 17496 1135 :=
  leaf [.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_290 : Solves topDown 52488 6967 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1019 : Solves topDown 52488 24463 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1748 : Solves topDown 52488 41959 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_290 : Solves topDown 17496 6967 :=
  split n2187_290 n2187_1019 n2187_1748

private theorem n2187_533 : Solves topDown 52488 12799 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1262 : Solves topDown 52488 30295 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1991 : Solves topDown 52488 47791 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_533 : Solves topDown 17496 12799 :=
  split n2187_533 n2187_1262 n2187_1991

private theorem n243_47 : Solves topDown 5832 1135 :=
  split n729_47 n729_290 n729_533

private theorem n243_128 : Solves topDown 5832 3079 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_209 : Solves topDown 157464 5023 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n6561_2396 : Solves topDown 157464 57511 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.I,.I,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n6561_4583 : Solves topDown 157464 109999 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n2187_209 : Solves topDown 52488 5023 :=
  split n6561_209 n6561_2396 n6561_4583

private theorem n2187_938 : Solves topDown 52488 22519 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1667 : Solves topDown 52488 40015 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_209 : Solves topDown 17496 5023 :=
  split n2187_209 n2187_938 n2187_1667

private theorem n729_452 : Solves topDown 17496 10855 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_695 : Solves topDown 52488 16687 :=
  leaf [.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n6561_1424 : Solves topDown 157464 34183 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_3611 : Solves topDown 157464 86671 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n6561_5798 : Solves topDown 157464 139159 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1424 : Solves topDown 52488 34183 :=
  split n6561_1424 n6561_3611 n6561_5798

private theorem n2187_2153 : Solves topDown 52488 51679 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_695 : Solves topDown 17496 16687 :=
  split n2187_695 n2187_1424 n2187_2153

private theorem n243_209 : Solves topDown 5832 5023 :=
  split n729_209 n729_452 n729_695

private theorem n81_47 : Solves topDown 1944 1135 :=
  split n243_47 n243_128 n243_209

private theorem n729_74 : Solves topDown 17496 1783 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_317 : Solves topDown 17496 7615 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_560 : Solves topDown 17496 13447 :=
  leaf [.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_74 : Solves topDown 5832 1783 :=
  split n729_74 n729_317 n729_560

private theorem n729_155 : Solves topDown 17496 3727 :=
  leaf [.E,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_398 : Solves topDown 17496 9559 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_641 : Solves topDown 17496 15391 :=
  leaf [.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_155 : Solves topDown 5832 3727 :=
  split n729_155 n729_398 n729_641

private theorem n243_236 : Solves topDown 5832 5671 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_74 : Solves topDown 1944 1783 :=
  split n243_74 n243_155 n243_236

private theorem n27_20 : Solves topDown 648 487 :=
  split n81_20 n81_47 n81_74

private theorem n9_2 : Solves topDown 216 55 :=
  split n27_2 n27_11 n27_20

private theorem n243_5 : Solves topDown 5832 127 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_86 : Solves topDown 52488 2071 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_815 : Solves topDown 52488 19567 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1544 : Solves topDown 52488 37063 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_86 : Solves topDown 17496 2071 :=
  split n2187_86 n2187_815 n2187_1544

private theorem n2187_329 : Solves topDown 52488 7903 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1058 : Solves topDown 52488 25399 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1787 : Solves topDown 52488 42895 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_329 : Solves topDown 17496 7903 :=
  split n2187_329 n2187_1058 n2187_1787

private theorem n729_572 : Solves topDown 17496 13735 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_86 : Solves topDown 5832 2071 :=
  split n729_86 n729_329 n729_572

private theorem n2187_167 : Solves topDown 52488 4015 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n2187_896 : Solves topDown 52488 21511 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1625 : Solves topDown 52488 39007 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_167 : Solves topDown 17496 4015 :=
  split n2187_167 n2187_896 n2187_1625

private theorem n2187_410 : Solves topDown 52488 9847 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1139 : Solves topDown 52488 27343 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1868 : Solves topDown 52488 44839 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_410 : Solves topDown 17496 9847 :=
  split n2187_410 n2187_1139 n2187_1868

private theorem n2187_653 : Solves topDown 52488 15679 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1382 : Solves topDown 52488 33175 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2111 : Solves topDown 52488 50671 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_653 : Solves topDown 17496 15679 :=
  split n2187_653 n2187_1382 n2187_2111

private theorem n243_167 : Solves topDown 5832 4015 :=
  split n729_167 n729_410 n729_653

private theorem n81_5 : Solves topDown 1944 127 :=
  split n243_5 n243_86 n243_167

private theorem n729_32 : Solves topDown 17496 775 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_275 : Solves topDown 17496 6607 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_518 : Solves topDown 52488 12439 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1247 : Solves topDown 52488 29935 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1976 : Solves topDown 52488 47431 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_518 : Solves topDown 17496 12439 :=
  split n2187_518 n2187_1247 n2187_1976

private theorem n243_32 : Solves topDown 5832 775 :=
  split n729_32 n729_275 n729_518

private theorem n2187_113 : Solves topDown 52488 2719 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_842 : Solves topDown 52488 20215 :=
  leaf [.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1571 : Solves topDown 52488 37711 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_113 : Solves topDown 17496 2719 :=
  split n2187_113 n2187_842 n2187_1571

private theorem n2187_356 : Solves topDown 52488 8551 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1085 : Solves topDown 52488 26047 :=
  leaf [.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_1814 : Solves topDown 157464 43543 :=
  leaf [.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_4001 : Solves topDown 157464 96031 :=
  leaf [.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_6188 : Solves topDown 157464 148519 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1814 : Solves topDown 52488 43543 :=
  split n6561_1814 n6561_4001 n6561_6188

private theorem n729_356 : Solves topDown 17496 8551 :=
  split n2187_356 n2187_1085 n2187_1814

private theorem n2187_599 : Solves topDown 52488 14383 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1328 : Solves topDown 52488 31879 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2057 : Solves topDown 52488 49375 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_599 : Solves topDown 17496 14383 :=
  split n2187_599 n2187_1328 n2187_2057

private theorem n243_113 : Solves topDown 5832 2719 :=
  split n729_113 n729_356 n729_599

private theorem n729_194 : Solves topDown 17496 4663 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_437 : Solves topDown 157464 10495 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2624 : Solves topDown 157464 62983 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_4811 : Solves topDown 157464 115471 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_437 : Solves topDown 52488 10495 :=
  split n6561_437 n6561_2624 n6561_4811

private theorem n2187_1166 : Solves topDown 52488 27991 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1895 : Solves topDown 52488 45487 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_437 : Solves topDown 17496 10495 :=
  split n2187_437 n2187_1166 n2187_1895

private theorem n729_680 : Solves topDown 17496 16327 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n243_194 : Solves topDown 5832 4663 :=
  split n729_194 n729_437 n729_680

private theorem n81_32 : Solves topDown 1944 775 :=
  split n243_32 n243_113 n243_194

private theorem n81_59 : Solves topDown 1944 1423 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_5 : Solves topDown 648 127 :=
  split n81_5 n81_32 n81_59

private theorem n243_14 : Solves topDown 5832 343 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n243_95 : Solves topDown 5832 2287 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_176 : Solves topDown 17496 4231 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_419 : Solves topDown 17496 10063 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_662 : Solves topDown 52488 15895 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I] (by decide +kernel)

private theorem n2187_1391 : Solves topDown 52488 33391 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_2120 : Solves topDown 52488 50887 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_662 : Solves topDown 17496 15895 :=
  split n2187_662 n2187_1391 n2187_2120

private theorem n243_176 : Solves topDown 5832 4231 :=
  split n729_176 n729_419 n729_662

private theorem n81_14 : Solves topDown 1944 343 :=
  split n243_14 n243_95 n243_176

private theorem n729_41 : Solves topDown 17496 991 :=
  leaf [.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_284 : Solves topDown 17496 6823 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n729_527 : Solves topDown 17496 12655 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n243_41 : Solves topDown 5832 991 :=
  split n729_41 n729_284 n729_527

private theorem n729_122 : Solves topDown 17496 2935 :=
  leaf [.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n6561_365 : Solves topDown 157464 8767 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n19683_2552 : Solves topDown 472392 61255 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_9113 : Solves topDown 472392 218719 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n19683_15674 : Solves topDown 472392 376183 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_2552 : Solves topDown 157464 61255 :=
  split n19683_2552 n19683_9113 n19683_15674

private theorem n6561_4739 : Solves topDown 157464 113743 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_365 : Solves topDown 52488 8767 :=
  split n6561_365 n6561_2552 n6561_4739

private theorem n2187_1094 : Solves topDown 52488 26263 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1823 : Solves topDown 52488 43759 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_365 : Solves topDown 17496 8767 :=
  split n2187_365 n2187_1094 n2187_1823

private theorem n2187_608 : Solves topDown 52488 14599 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n2187_1337 : Solves topDown 52488 32095 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2066 : Solves topDown 157464 49591 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4253 : Solves topDown 157464 102079 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n6561_6440 : Solves topDown 157464 154567 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2066 : Solves topDown 52488 49591 :=
  split n6561_2066 n6561_4253 n6561_6440

private theorem n729_608 : Solves topDown 17496 14599 :=
  split n2187_608 n2187_1337 n2187_2066

private theorem n243_122 : Solves topDown 5832 2935 :=
  split n729_122 n729_365 n729_608

private theorem n243_203 : Solves topDown 5832 4879 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_41 : Solves topDown 1944 991 :=
  split n243_41 n243_122 n243_203

private theorem n2187_68 : Solves topDown 52488 1639 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_797 : Solves topDown 52488 19135 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_1526 : Solves topDown 52488 36631 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n729_68 : Solves topDown 17496 1639 :=
  split n2187_68 n2187_797 n2187_1526

private theorem n729_311 : Solves topDown 17496 7471 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_554 : Solves topDown 52488 13303 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n6561_1283 : Solves topDown 157464 30799 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I] (by decide +kernel)

private theorem n6561_3470 : Solves topDown 157464 83287 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_5657 : Solves topDown 157464 135775 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1283 : Solves topDown 52488 30799 :=
  split n6561_1283 n6561_3470 n6561_5657

private theorem n2187_2012 : Solves topDown 52488 48295 :=
  leaf [.E,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_554 : Solves topDown 17496 13303 :=
  split n2187_554 n2187_1283 n2187_2012

private theorem n243_68 : Solves topDown 5832 1639 :=
  split n729_68 n729_311 n729_554

private theorem n243_149 : Solves topDown 5832 3583 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_230 : Solves topDown 52488 5527 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_959 : Solves topDown 52488 23023 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n2187_1688 : Solves topDown 52488 40519 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n729_230 : Solves topDown 17496 5527 :=
  split n2187_230 n2187_959 n2187_1688

private theorem n729_473 : Solves topDown 17496 11359 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_716 : Solves topDown 52488 17191 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1445 : Solves topDown 52488 34687 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2174 : Solves topDown 52488 52183 :=
  leaf [.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_716 : Solves topDown 17496 17191 :=
  split n2187_716 n2187_1445 n2187_2174

private theorem n243_230 : Solves topDown 5832 5527 :=
  split n729_230 n729_473 n729_716

private theorem n81_68 : Solves topDown 1944 1639 :=
  split n243_68 n243_149 n243_230

private theorem n27_14 : Solves topDown 648 343 :=
  split n81_14 n81_41 n81_68

private theorem n729_23 : Solves topDown 17496 559 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_266 : Solves topDown 52488 6391 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_995 : Solves topDown 52488 23887 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1724 : Solves topDown 52488 41383 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_266 : Solves topDown 17496 6391 :=
  split n2187_266 n2187_995 n2187_1724

private theorem n2187_509 : Solves topDown 52488 12223 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1238 : Solves topDown 52488 29719 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1967 : Solves topDown 52488 47215 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_509 : Solves topDown 17496 12223 :=
  split n2187_509 n2187_1238 n2187_1967

private theorem n243_23 : Solves topDown 5832 559 :=
  split n729_23 n729_266 n729_509

private theorem n6561_104 : Solves topDown 157464 2503 :=
  leaf [.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n6561_2291 : Solves topDown 157464 54991 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n6561_4478 : Solves topDown 157464 107479 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_104 : Solves topDown 52488 2503 :=
  split n6561_104 n6561_2291 n6561_4478

private theorem n2187_833 : Solves topDown 52488 19999 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.I,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1562 : Solves topDown 52488 37495 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n729_104 : Solves topDown 17496 2503 :=
  split n2187_104 n2187_833 n2187_1562

private theorem n2187_347 : Solves topDown 52488 8335 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n2187_1076 : Solves topDown 52488 25831 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1805 : Solves topDown 52488 43327 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_347 : Solves topDown 17496 8335 :=
  split n2187_347 n2187_1076 n2187_1805

private theorem n729_590 : Solves topDown 17496 14167 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_104 : Solves topDown 5832 2503 :=
  split n729_104 n729_347 n729_590

private theorem n243_185 : Solves topDown 5832 4447 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_23 : Solves topDown 1944 559 :=
  split n243_23 n243_104 n243_185

private theorem n729_50 : Solves topDown 17496 1207 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.Z,.H,.H] (by decide +kernel)

private theorem n2187_293 : Solves topDown 52488 7039 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.H] (by decide +kernel)

private theorem n2187_1022 : Solves topDown 52488 24535 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_1751 : Solves topDown 157464 42031 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n19683_3938 : Solves topDown 472392 94519 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_10499 : Solves topDown 472392 251983 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.H] (by decide +kernel)

private theorem n19683_17060 : Solves topDown 472392 409447 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3938 : Solves topDown 157464 94519 :=
  split n19683_3938 n19683_10499 n19683_17060

private theorem n6561_6125 : Solves topDown 157464 147007 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.H] (by decide +kernel)

private theorem n2187_1751 : Solves topDown 52488 42031 :=
  split n6561_1751 n6561_3938 n6561_6125

private theorem n729_293 : Solves topDown 17496 7039 :=
  split n2187_293 n2187_1022 n2187_1751

private theorem n2187_536 : Solves topDown 52488 12871 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1265 : Solves topDown 52488 30367 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.H] (by decide +kernel)

private theorem n6561_1994 : Solves topDown 157464 47863 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.H] (by decide +kernel)

private theorem n6561_4181 : Solves topDown 157464 100351 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6368 : Solves topDown 157464 152839 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.H] (by decide +kernel)

private theorem n2187_1994 : Solves topDown 52488 47863 :=
  split n6561_1994 n6561_4181 n6561_6368

private theorem n729_536 : Solves topDown 17496 12871 :=
  split n2187_536 n2187_1265 n2187_1994

private theorem n243_50 : Solves topDown 5832 1207 :=
  split n729_50 n729_293 n729_536

private theorem n2187_131 : Solves topDown 52488 3151 :=
  leaf [.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n2187_860 : Solves topDown 52488 20647 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1589 : Solves topDown 52488 38143 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.H] (by decide +kernel)

private theorem n729_131 : Solves topDown 17496 3151 :=
  split n2187_131 n2187_860 n2187_1589

private theorem n729_374 : Solves topDown 17496 8983 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_617 : Solves topDown 17496 14815 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_131 : Solves topDown 5832 3151 :=
  split n729_131 n729_374 n729_617

private theorem n729_212 : Solves topDown 17496 5095 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H] (by decide +kernel)

private theorem n2187_455 : Solves topDown 52488 10927 :=
  leaf [.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1184 : Solves topDown 52488 28423 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.H] (by decide +kernel)

private theorem n2187_1913 : Solves topDown 52488 45919 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_455 : Solves topDown 17496 10927 :=
  split n2187_455 n2187_1184 n2187_1913

private theorem n729_698 : Solves topDown 17496 16759 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.H] (by decide +kernel)

private theorem n243_212 : Solves topDown 5832 5095 :=
  split n729_212 n729_455 n729_698

private theorem n81_50 : Solves topDown 1944 1207 :=
  split n243_50 n243_131 n243_212

private theorem n729_77 : Solves topDown 17496 1855 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_320 : Solves topDown 17496 7687 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_563 : Solves topDown 17496 13519 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_77 : Solves topDown 5832 1855 :=
  split n729_77 n729_320 n729_563

private theorem n729_158 : Solves topDown 17496 3799 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_401 : Solves topDown 17496 9631 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_644 : Solves topDown 52488 15463 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1373 : Solves topDown 157464 32959 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3560 : Solves topDown 157464 85447 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5747 : Solves topDown 157464 137935 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_1373 : Solves topDown 52488 32959 :=
  split n6561_1373 n6561_3560 n6561_5747

private theorem n2187_2102 : Solves topDown 52488 50455 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_644 : Solves topDown 17496 15463 :=
  split n2187_644 n2187_1373 n2187_2102

private theorem n243_158 : Solves topDown 5832 3799 :=
  split n729_158 n729_401 n729_644

private theorem n2187_239 : Solves topDown 52488 5743 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_968 : Solves topDown 52488 23239 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1697 : Solves topDown 52488 40735 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_239 : Solves topDown 17496 5743 :=
  split n2187_239 n2187_968 n2187_1697

private theorem n729_482 : Solves topDown 17496 11575 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_725 : Solves topDown 17496 17407 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_239 : Solves topDown 5832 5743 :=
  split n729_239 n729_482 n729_725

private theorem n81_77 : Solves topDown 1944 1855 :=
  split n243_77 n243_158 n243_239

private theorem n27_23 : Solves topDown 648 559 :=
  split n81_23 n81_50 n81_77

private theorem n9_5 : Solves topDown 216 127 :=
  split n27_5 n27_14 n27_23

private theorem n2187_8 : Solves topDown 52488 199 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_737 : Solves topDown 52488 17695 :=
  leaf [.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1466 : Solves topDown 52488 35191 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_8 : Solves topDown 17496 199 :=
  split n2187_8 n2187_737 n2187_1466

private theorem n2187_251 : Solves topDown 52488 6031 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.Z,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_980 : Solves topDown 52488 23527 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_1709 : Solves topDown 157464 41023 :=
  leaf [.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3896 : Solves topDown 157464 93511 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_6083 : Solves topDown 157464 145999 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1709 : Solves topDown 52488 41023 :=
  split n6561_1709 n6561_3896 n6561_6083

private theorem n729_251 : Solves topDown 17496 6031 :=
  split n2187_251 n2187_980 n2187_1709

private theorem n2187_494 : Solves topDown 52488 11863 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1223 : Solves topDown 52488 29359 :=
  leaf [.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1952 : Solves topDown 52488 46855 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_494 : Solves topDown 17496 11863 :=
  split n2187_494 n2187_1223 n2187_1952

private theorem n243_8 : Solves topDown 5832 199 :=
  split n729_8 n729_251 n729_494

private theorem n729_89 : Solves topDown 17496 2143 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_332 : Solves topDown 52488 7975 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1061 : Solves topDown 52488 25471 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1790 : Solves topDown 52488 42967 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_332 : Solves topDown 17496 7975 :=
  split n2187_332 n2187_1061 n2187_1790

private theorem n2187_575 : Solves topDown 52488 13807 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1304 : Solves topDown 52488 31303 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_2033 : Solves topDown 52488 48799 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_575 : Solves topDown 17496 13807 :=
  split n2187_575 n2187_1304 n2187_2033

private theorem n243_89 : Solves topDown 5832 2143 :=
  split n729_89 n729_332 n729_575

private theorem n243_170 : Solves topDown 5832 4087 :=
  leaf [.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_8 : Solves topDown 1944 199 :=
  split n243_8 n243_89 n243_170

private theorem n729_35 : Solves topDown 17496 847 :=
  leaf [.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H] (by decide +kernel)

private theorem n729_278 : Solves topDown 17496 6679 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_521 : Solves topDown 17496 12511 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_35 : Solves topDown 5832 847 :=
  split n729_35 n729_278 n729_521

private theorem n243_116 : Solves topDown 5832 2791 :=
  leaf [.E,.I,.E,.I,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n729_197 : Solves topDown 17496 4735 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_440 : Solves topDown 17496 10567 :=
  leaf [.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_683 : Solves topDown 17496 16399 :=
  leaf [.E,.I,.E,.I,.I,.E,.I,.I,.E,.I,.I] (by decide +kernel)

private theorem n243_197 : Solves topDown 5832 4735 :=
  split n729_197 n729_440 n729_683

private theorem n81_35 : Solves topDown 1944 847 :=
  split n243_35 n243_116 n243_197

private theorem n81_62 : Solves topDown 1944 1495 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_8 : Solves topDown 648 199 :=
  split n81_8 n81_35 n81_62

private theorem n27_17 : Solves topDown 648 415 :=
  leaf [.E,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n81_26 : Solves topDown 1944 631 :=
  leaf [.E,.I,.E,.Z,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_53 : Solves topDown 52488 1279 :=
  leaf [.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n2187_782 : Solves topDown 52488 18775 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1511 : Solves topDown 52488 36271 :=
  leaf [.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_53 : Solves topDown 17496 1279 :=
  split n2187_53 n2187_782 n2187_1511

private theorem n729_296 : Solves topDown 17496 7111 :=
  leaf [.U,.O,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_539 : Solves topDown 17496 12943 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_53 : Solves topDown 5832 1279 :=
  split n729_53 n729_296 n729_539

private theorem n2187_134 : Solves topDown 52488 3223 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.Z,.H,.I,.I] (by decide +kernel)

private theorem n2187_863 : Solves topDown 52488 20719 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1592 : Solves topDown 52488 38215 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_134 : Solves topDown 17496 3223 :=
  split n2187_134 n2187_863 n2187_1592

private theorem n2187_377 : Solves topDown 52488 9055 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1106 : Solves topDown 52488 26551 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1835 : Solves topDown 52488 44047 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n729_377 : Solves topDown 17496 9055 :=
  split n2187_377 n2187_1106 n2187_1835

private theorem n729_620 : Solves topDown 17496 14887 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_134 : Solves topDown 5832 3223 :=
  split n729_134 n729_377 n729_620

private theorem n729_215 : Solves topDown 17496 5167 :=
  leaf [.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_458 : Solves topDown 17496 10999 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_701 : Solves topDown 52488 16831 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1430 : Solves topDown 52488 34327 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_2159 : Solves topDown 52488 51823 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_701 : Solves topDown 17496 16831 :=
  split n2187_701 n2187_1430 n2187_2159

private theorem n243_215 : Solves topDown 5832 5167 :=
  split n729_215 n729_458 n729_701

private theorem n81_53 : Solves topDown 1944 1279 :=
  split n243_53 n243_134 n243_215

private theorem n243_80 : Solves topDown 5832 1927 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_161 : Solves topDown 17496 3871 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_404 : Solves topDown 17496 9703 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_647 : Solves topDown 17496 15535 :=
  leaf [.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_161 : Solves topDown 5832 3871 :=
  split n729_161 n729_404 n729_647

private theorem n729_242 : Solves topDown 17496 5815 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_485 : Solves topDown 17496 11647 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_728 : Solves topDown 17496 17479 :=
  leaf [.E,.E,.E,.I,.I,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_242 : Solves topDown 5832 5815 :=
  split n729_242 n729_485 n729_728

private theorem n81_80 : Solves topDown 1944 1927 :=
  split n243_80 n243_161 n243_242

private theorem n27_26 : Solves topDown 648 631 :=
  split n81_26 n81_53 n81_80

private theorem n9_8 : Solves topDown 216 199 :=
  split n27_8 n27_17 n27_26

private theorem n3_2 : Solves topDown 72 55 :=
  split n9_2 n9_5 n9_8

theorem solved : Solves topDown 24 7 :=
  split n3_0 n3_1 n3_2

#print axioms solved
end TopDown7

namespace TopDown15

private theorem n729_0 : Solves topDown 17496 15 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_243 : Solves topDown 157464 5847 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n6561_2430 : Solves topDown 157464 58335 :=
  leaf [.U,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4617 : Solves topDown 157464 110823 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_243 : Solves topDown 52488 5847 :=
  split n6561_243 n6561_2430 n6561_4617

private theorem n2187_972 : Solves topDown 52488 23343 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_1701 : Solves topDown 157464 40839 :=
  leaf [.U,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3888 : Solves topDown 157464 93327 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_6075 : Solves topDown 157464 145815 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1701 : Solves topDown 52488 40839 :=
  split n6561_1701 n6561_3888 n6561_6075

private theorem n729_243 : Solves topDown 17496 5847 :=
  split n2187_243 n2187_972 n2187_1701

private theorem n2187_486 : Solves topDown 52488 11679 :=
  leaf [.U,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1215 : Solves topDown 52488 29175 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_1944 : Solves topDown 157464 46671 :=
  leaf [.U,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4131 : Solves topDown 157464 99159 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_6318 : Solves topDown 157464 151647 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1944 : Solves topDown 52488 46671 :=
  split n6561_1944 n6561_4131 n6561_6318

private theorem n729_486 : Solves topDown 17496 11679 :=
  split n2187_486 n2187_1215 n2187_1944

private theorem n243_0 : Solves topDown 5832 15 :=
  split n729_0 n729_243 n729_486

private theorem n2187_81 : Solves topDown 52488 1959 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_810 : Solves topDown 157464 19455 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_2997 : Solves topDown 157464 71943 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_5184 : Solves topDown 157464 124431 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_810 : Solves topDown 52488 19455 :=
  split n6561_810 n6561_2997 n6561_5184

private theorem n2187_1539 : Solves topDown 52488 36951 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_81 : Solves topDown 17496 1959 :=
  split n2187_81 n2187_810 n2187_1539

private theorem n6561_324 : Solves topDown 157464 7791 :=
  leaf [.U,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n6561_2511 : Solves topDown 157464 60279 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4698 : Solves topDown 157464 112767 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_324 : Solves topDown 52488 7791 :=
  split n6561_324 n6561_2511 n6561_4698

private theorem n2187_1053 : Solves topDown 52488 25287 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1782 : Solves topDown 52488 42783 :=
  leaf [.U,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_324 : Solves topDown 17496 7791 :=
  split n2187_324 n2187_1053 n2187_1782

private theorem n6561_567 : Solves topDown 157464 13623 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n6561_2754 : Solves topDown 157464 66111 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_4941 : Solves topDown 472392 118599 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n19683_11502 : Solves topDown 472392 276063 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_18063 : Solves topDown 472392 433527 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_4941 : Solves topDown 157464 118599 :=
  split n19683_4941 n19683_11502 n19683_18063

private theorem n2187_567 : Solves topDown 52488 13623 :=
  split n6561_567 n6561_2754 n6561_4941

private theorem n2187_1296 : Solves topDown 52488 31119 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_2025 : Solves topDown 52488 48615 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_567 : Solves topDown 17496 13623 :=
  split n2187_567 n2187_1296 n2187_2025

private theorem n243_81 : Solves topDown 5832 1959 :=
  split n729_81 n729_324 n729_567

private theorem n2187_162 : Solves topDown 52488 3903 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_891 : Solves topDown 52488 21399 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n19683_1620 : Solves topDown 472392 38895 :=
  leaf [.U,.E,.I,.I,.U,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n19683_8181 : Solves topDown 472392 196359 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n19683_14742 : Solves topDown 472392 353823 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_1620 : Solves topDown 157464 38895 :=
  split n19683_1620 n19683_8181 n19683_14742

private theorem n6561_3807 : Solves topDown 157464 91383 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5994 : Solves topDown 157464 143871 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1620 : Solves topDown 52488 38895 :=
  split n6561_1620 n6561_3807 n6561_5994

private theorem n729_162 : Solves topDown 17496 3903 :=
  split n2187_162 n2187_891 n2187_1620

private theorem n729_405 : Solves topDown 17496 9735 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_648 : Solves topDown 52488 15567 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1377 : Solves topDown 52488 33063 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2106 : Solves topDown 157464 50559 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_4293 : Solves topDown 157464 103047 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_6480 : Solves topDown 157464 155535 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2106 : Solves topDown 52488 50559 :=
  split n6561_2106 n6561_4293 n6561_6480

private theorem n729_648 : Solves topDown 17496 15567 :=
  split n2187_648 n2187_1377 n2187_2106

private theorem n243_162 : Solves topDown 5832 3903 :=
  split n729_162 n729_405 n729_648

private theorem n81_0 : Solves topDown 1944 15 :=
  split n243_0 n243_81 n243_162

private theorem n2187_27 : Solves topDown 52488 663 :=
  leaf [.U,.E,.I,.I,.U,.E,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n2187_756 : Solves topDown 52488 18159 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1485 : Solves topDown 52488 35655 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n729_27 : Solves topDown 17496 663 :=
  split n2187_27 n2187_756 n2187_1485

private theorem n6561_270 : Solves topDown 157464 6495 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2457 : Solves topDown 157464 58983 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4644 : Solves topDown 157464 111471 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_270 : Solves topDown 52488 6495 :=
  split n6561_270 n6561_2457 n6561_4644

private theorem n2187_999 : Solves topDown 52488 23991 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_1728 : Solves topDown 157464 41487 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3915 : Solves topDown 157464 93975 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6102 : Solves topDown 157464 146463 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.I,.I,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1728 : Solves topDown 52488 41487 :=
  split n6561_1728 n6561_3915 n6561_6102

private theorem n729_270 : Solves topDown 17496 6495 :=
  split n2187_270 n2187_999 n2187_1728

private theorem n6561_513 : Solves topDown 157464 12327 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2700 : Solves topDown 157464 64815 :=
  leaf [.U,.E,.I,.I,.U,.E,.I,.E,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n6561_4887 : Solves topDown 157464 117303 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_513 : Solves topDown 52488 12327 :=
  split n6561_513 n6561_2700 n6561_4887

private theorem n2187_1242 : Solves topDown 52488 29823 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1971 : Solves topDown 52488 47319 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_513 : Solves topDown 17496 12327 :=
  split n2187_513 n2187_1242 n2187_1971

private theorem n243_27 : Solves topDown 5832 663 :=
  split n729_27 n729_270 n729_513

private theorem n729_108 : Solves topDown 17496 2607 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_351 : Solves topDown 52488 8439 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_1080 : Solves topDown 52488 25935 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1809 : Solves topDown 52488 43431 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_351 : Solves topDown 17496 8439 :=
  split n2187_351 n2187_1080 n2187_1809

private theorem n2187_594 : Solves topDown 52488 14271 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1323 : Solves topDown 157464 31767 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3510 : Solves topDown 157464 84255 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5697 : Solves topDown 157464 136743 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.I,.I,.I,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_1323 : Solves topDown 52488 31767 :=
  split n6561_1323 n6561_3510 n6561_5697

private theorem n2187_2052 : Solves topDown 52488 49263 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_594 : Solves topDown 17496 14271 :=
  split n2187_594 n2187_1323 n2187_2052

private theorem n243_108 : Solves topDown 5832 2607 :=
  split n729_108 n729_351 n729_594

private theorem n729_189 : Solves topDown 17496 4551 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_432 : Solves topDown 17496 10383 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_675 : Solves topDown 52488 16215 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1404 : Solves topDown 52488 33711 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2133 : Solves topDown 52488 51207 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_675 : Solves topDown 17496 16215 :=
  split n2187_675 n2187_1404 n2187_2133

private theorem n243_189 : Solves topDown 5832 4551 :=
  split n729_189 n729_432 n729_675

private theorem n81_27 : Solves topDown 1944 663 :=
  split n243_27 n243_108 n243_189

private theorem n729_54 : Solves topDown 17496 1311 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_297 : Solves topDown 52488 7143 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1026 : Solves topDown 52488 24639 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_1755 : Solves topDown 157464 42135 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3942 : Solves topDown 157464 94623 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6129 : Solves topDown 157464 147111 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1755 : Solves topDown 52488 42135 :=
  split n6561_1755 n6561_3942 n6561_6129

private theorem n729_297 : Solves topDown 17496 7143 :=
  split n2187_297 n2187_1026 n2187_1755

private theorem n729_540 : Solves topDown 17496 12975 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_54 : Solves topDown 5832 1311 :=
  split n729_54 n729_297 n729_540

private theorem n2187_135 : Solves topDown 52488 3255 :=
  leaf [.U,.E,.Z,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_864 : Solves topDown 52488 20751 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1593 : Solves topDown 52488 38247 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_135 : Solves topDown 17496 3255 :=
  split n2187_135 n2187_864 n2187_1593

private theorem n729_378 : Solves topDown 17496 9087 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_621 : Solves topDown 52488 14919 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1350 : Solves topDown 52488 32415 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_2079 : Solves topDown 52488 49911 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_621 : Solves topDown 17496 14919 :=
  split n2187_621 n2187_1350 n2187_2079

private theorem n243_135 : Solves topDown 5832 3255 :=
  split n729_135 n729_378 n729_621

private theorem n19683_216 : Solves topDown 472392 5199 :=
  leaf [.U,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n19683_6777 : Solves topDown 472392 162663 :=
  leaf [.U,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n19683_13338 : Solves topDown 472392 320127 :=
  leaf [.U,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_216 : Solves topDown 157464 5199 :=
  split n19683_216 n19683_6777 n19683_13338

private theorem n6561_2403 : Solves topDown 157464 57687 :=
  leaf [.U,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4590 : Solves topDown 157464 110175 :=
  leaf [.U,.E,.I,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_216 : Solves topDown 52488 5199 :=
  split n6561_216 n6561_2403 n6561_4590

private theorem n2187_945 : Solves topDown 52488 22695 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1674 : Solves topDown 52488 40191 :=
  leaf [.U,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_216 : Solves topDown 17496 5199 :=
  split n2187_216 n2187_945 n2187_1674

private theorem n2187_459 : Solves topDown 52488 11031 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1188 : Solves topDown 52488 28527 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1917 : Solves topDown 52488 46023 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_459 : Solves topDown 17496 11031 :=
  split n2187_459 n2187_1188 n2187_1917

private theorem n6561_702 : Solves topDown 157464 16863 :=
  leaf [.U,.E,.I,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_2889 : Solves topDown 157464 69351 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_5076 : Solves topDown 157464 121839 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_702 : Solves topDown 52488 16863 :=
  split n6561_702 n6561_2889 n6561_5076

private theorem n6561_1431 : Solves topDown 157464 34359 :=
  leaf [.U,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n6561_3618 : Solves topDown 157464 86847 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5805 : Solves topDown 157464 139335 :=
  leaf [.U,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1431 : Solves topDown 52488 34359 :=
  split n6561_1431 n6561_3618 n6561_5805

private theorem n2187_2160 : Solves topDown 52488 51855 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_702 : Solves topDown 17496 16863 :=
  split n2187_702 n2187_1431 n2187_2160

private theorem n243_216 : Solves topDown 5832 5199 :=
  split n729_216 n729_459 n729_702

private theorem n81_54 : Solves topDown 1944 1311 :=
  split n243_54 n243_135 n243_216

private theorem n27_0 : Solves topDown 648 15 :=
  split n81_0 n81_27 n81_54

private theorem n6561_9 : Solves topDown 157464 231 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_2196 : Solves topDown 472392 52719 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n19683_8757 : Solves topDown 472392 210183 :=
  leaf [.U,.E,.I,.I,.U,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_15318 : Solves topDown 472392 367647 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2196 : Solves topDown 157464 52719 :=
  split n19683_2196 n19683_8757 n19683_15318

private theorem n6561_4383 : Solves topDown 157464 105207 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_9 : Solves topDown 52488 231 :=
  split n6561_9 n6561_2196 n6561_4383

private theorem n6561_738 : Solves topDown 157464 17727 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2925 : Solves topDown 157464 70215 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5112 : Solves topDown 157464 122703 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_738 : Solves topDown 52488 17727 :=
  split n6561_738 n6561_2925 n6561_5112

private theorem n6561_1467 : Solves topDown 157464 35223 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3654 : Solves topDown 157464 87711 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5841 : Solves topDown 157464 140199 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1467 : Solves topDown 52488 35223 :=
  split n6561_1467 n6561_3654 n6561_5841

private theorem n729_9 : Solves topDown 17496 231 :=
  split n2187_9 n2187_738 n2187_1467

private theorem n729_252 : Solves topDown 17496 6063 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_495 : Solves topDown 17496 11895 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_9 : Solves topDown 5832 231 :=
  split n729_9 n729_252 n729_495

private theorem n2187_90 : Solves topDown 52488 2175 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_819 : Solves topDown 52488 19671 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1548 : Solves topDown 52488 37167 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_90 : Solves topDown 17496 2175 :=
  split n2187_90 n2187_819 n2187_1548

private theorem n6561_333 : Solves topDown 157464 8007 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2520 : Solves topDown 157464 60495 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_4707 : Solves topDown 157464 112983 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_333 : Solves topDown 52488 8007 :=
  split n6561_333 n6561_2520 n6561_4707

private theorem n2187_1062 : Solves topDown 52488 25503 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1791 : Solves topDown 52488 42999 :=
  leaf [.U,.E,.I,.I,.U,.E,.I,.I,.Z,.H,.I,.I] (by decide +kernel)

private theorem n729_333 : Solves topDown 17496 8007 :=
  split n2187_333 n2187_1062 n2187_1791

private theorem n729_576 : Solves topDown 17496 13839 :=
  leaf [.U,.E,.I,.I,.U,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_90 : Solves topDown 5832 2175 :=
  split n729_90 n729_333 n729_576

private theorem n2187_171 : Solves topDown 52488 4119 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_900 : Solves topDown 52488 21615 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1629 : Solves topDown 52488 39111 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_171 : Solves topDown 17496 4119 :=
  split n2187_171 n2187_900 n2187_1629

private theorem n6561_414 : Solves topDown 157464 9951 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2601 : Solves topDown 157464 62439 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4788 : Solves topDown 157464 114927 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_414 : Solves topDown 52488 9951 :=
  split n6561_414 n6561_2601 n6561_4788

private theorem n2187_1143 : Solves topDown 52488 27447 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_1872 : Solves topDown 157464 44943 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4059 : Solves topDown 157464 97431 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_6246 : Solves topDown 472392 149919 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_12807 : Solves topDown 472392 307383 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_19368 : Solves topDown 472392 464847 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6246 : Solves topDown 157464 149919 :=
  split n19683_6246 n19683_12807 n19683_19368

private theorem n2187_1872 : Solves topDown 52488 44943 :=
  split n6561_1872 n6561_4059 n6561_6246

private theorem n729_414 : Solves topDown 17496 9951 :=
  split n2187_414 n2187_1143 n2187_1872

private theorem n729_657 : Solves topDown 17496 15783 :=
  leaf [.U,.E,.I,.I,.U,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n243_171 : Solves topDown 5832 4119 :=
  split n729_171 n729_414 n729_657

private theorem n81_9 : Solves topDown 1944 231 :=
  split n243_9 n243_90 n243_171

private theorem n243_36 : Solves topDown 5832 879 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_117 : Solves topDown 17496 2823 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_360 : Solves topDown 52488 8655 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1089 : Solves topDown 52488 26151 :=
  leaf [.U,.E,.I,.I,.U,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1818 : Solves topDown 157464 43647 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4005 : Solves topDown 157464 96135 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_6192 : Solves topDown 472392 148623 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_12753 : Solves topDown 472392 306087 :=
  leaf [.U,.E,.I,.I,.U,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_19314 : Solves topDown 472392 463551 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6192 : Solves topDown 157464 148623 :=
  split n19683_6192 n19683_12753 n19683_19314

private theorem n2187_1818 : Solves topDown 52488 43647 :=
  split n6561_1818 n6561_4005 n6561_6192

private theorem n729_360 : Solves topDown 17496 8655 :=
  split n2187_360 n2187_1089 n2187_1818

private theorem n2187_603 : Solves topDown 52488 14487 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1332 : Solves topDown 52488 31983 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2061 : Solves topDown 52488 49479 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_603 : Solves topDown 17496 14487 :=
  split n2187_603 n2187_1332 n2187_2061

private theorem n243_117 : Solves topDown 5832 2823 :=
  split n729_117 n729_360 n729_603

private theorem n729_198 : Solves topDown 17496 4767 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_441 : Solves topDown 157464 10599 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2628 : Solves topDown 157464 63087 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4815 : Solves topDown 157464 115575 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_441 : Solves topDown 52488 10599 :=
  split n6561_441 n6561_2628 n6561_4815

private theorem n2187_1170 : Solves topDown 52488 28095 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_1899 : Solves topDown 472392 45591 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_8460 : Solves topDown 472392 203055 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_15021 : Solves topDown 472392 360519 :=
  leaf [.U,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_1899 : Solves topDown 157464 45591 :=
  split n19683_1899 n19683_8460 n19683_15021

private theorem n6561_4086 : Solves topDown 157464 98079 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6273 : Solves topDown 157464 150567 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1899 : Solves topDown 52488 45591 :=
  split n6561_1899 n6561_4086 n6561_6273

private theorem n729_441 : Solves topDown 17496 10599 :=
  split n2187_441 n2187_1170 n2187_1899

private theorem n6561_684 : Solves topDown 157464 16431 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2871 : Solves topDown 157464 68919 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_5058 : Solves topDown 472392 121407 :=
  leaf [.U,.E,.I,.I,.U,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_11619 : Solves topDown 472392 278871 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_18180 : Solves topDown 472392 436335 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5058 : Solves topDown 157464 121407 :=
  split n19683_5058 n19683_11619 n19683_18180

private theorem n2187_684 : Solves topDown 52488 16431 :=
  split n6561_684 n6561_2871 n6561_5058

private theorem n2187_1413 : Solves topDown 52488 33927 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2142 : Solves topDown 52488 51423 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_684 : Solves topDown 17496 16431 :=
  split n2187_684 n2187_1413 n2187_2142

private theorem n243_198 : Solves topDown 5832 4767 :=
  split n729_198 n729_441 n729_684

private theorem n81_36 : Solves topDown 1944 879 :=
  split n243_36 n243_117 n243_198

private theorem n2187_63 : Solves topDown 52488 1527 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_792 : Solves topDown 157464 19023 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_2979 : Solves topDown 157464 71511 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_5166 : Solves topDown 472392 123999 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n59049_11727 : Solves topDown 1417176 281463 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n59049_31410 : Solves topDown 1417176 753855 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n59049_51093 : Solves topDown 1417176 1226247 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_11727 : Solves topDown 472392 281463 :=
  split n59049_11727 n59049_31410 n59049_51093

private theorem n19683_18288 : Solves topDown 472392 438927 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n6561_5166 : Solves topDown 157464 123999 :=
  split n19683_5166 n19683_11727 n19683_18288

private theorem n2187_792 : Solves topDown 52488 19023 :=
  split n6561_792 n6561_2979 n6561_5166

private theorem n2187_1521 : Solves topDown 52488 36519 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_63 : Solves topDown 17496 1527 :=
  split n2187_63 n2187_792 n2187_1521

private theorem n6561_306 : Solves topDown 157464 7359 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2493 : Solves topDown 157464 59847 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4680 : Solves topDown 157464 112335 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_306 : Solves topDown 52488 7359 :=
  split n6561_306 n6561_2493 n6561_4680

private theorem n2187_1035 : Solves topDown 52488 24855 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1764 : Solves topDown 52488 42351 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_306 : Solves topDown 17496 7359 :=
  split n2187_306 n2187_1035 n2187_1764

private theorem n6561_549 : Solves topDown 157464 13191 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_2736 : Solves topDown 157464 65679 :=
  leaf [.U,.E,.I,.I,.U,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n6561_4923 : Solves topDown 157464 118167 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_549 : Solves topDown 52488 13191 :=
  split n6561_549 n6561_2736 n6561_4923

private theorem n2187_1278 : Solves topDown 52488 30687 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2007 : Solves topDown 157464 48183 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4194 : Solves topDown 157464 100671 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6381 : Solves topDown 157464 153159 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2007 : Solves topDown 52488 48183 :=
  split n6561_2007 n6561_4194 n6561_6381

private theorem n729_549 : Solves topDown 17496 13191 :=
  split n2187_549 n2187_1278 n2187_2007

private theorem n243_63 : Solves topDown 5832 1527 :=
  split n729_63 n729_306 n729_549

private theorem n2187_144 : Solves topDown 52488 3471 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_873 : Solves topDown 157464 20967 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3060 : Solves topDown 157464 73455 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5247 : Solves topDown 157464 125943 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_873 : Solves topDown 52488 20967 :=
  split n6561_873 n6561_3060 n6561_5247

private theorem n2187_1602 : Solves topDown 52488 38463 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_144 : Solves topDown 17496 3471 :=
  split n2187_144 n2187_873 n2187_1602

private theorem n19683_387 : Solves topDown 472392 9303 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n19683_6948 : Solves topDown 472392 166767 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_13509 : Solves topDown 472392 324231 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_387 : Solves topDown 157464 9303 :=
  split n19683_387 n19683_6948 n19683_13509

private theorem n6561_2574 : Solves topDown 157464 61791 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4761 : Solves topDown 157464 114279 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_387 : Solves topDown 52488 9303 :=
  split n6561_387 n6561_2574 n6561_4761

private theorem n6561_1116 : Solves topDown 157464 26799 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_3303 : Solves topDown 157464 79287 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5490 : Solves topDown 157464 131775 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1116 : Solves topDown 52488 26799 :=
  split n6561_1116 n6561_3303 n6561_5490

private theorem n6561_1845 : Solves topDown 157464 44295 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4032 : Solves topDown 157464 96783 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6219 : Solves topDown 157464 149271 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1845 : Solves topDown 52488 44295 :=
  split n6561_1845 n6561_4032 n6561_6219

private theorem n729_387 : Solves topDown 17496 9303 :=
  split n2187_387 n2187_1116 n2187_1845

private theorem n729_630 : Solves topDown 17496 15135 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_144 : Solves topDown 5832 3471 :=
  split n729_144 n729_387 n729_630

private theorem n729_225 : Solves topDown 17496 5415 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_468 : Solves topDown 52488 11247 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1197 : Solves topDown 157464 28743 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3384 : Solves topDown 157464 81231 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5571 : Solves topDown 157464 133719 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1197 : Solves topDown 52488 28743 :=
  split n6561_1197 n6561_3384 n6561_5571

private theorem n2187_1926 : Solves topDown 52488 46239 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_468 : Solves topDown 17496 11247 :=
  split n2187_468 n2187_1197 n2187_1926

private theorem n729_711 : Solves topDown 17496 17079 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_225 : Solves topDown 5832 5415 :=
  split n729_225 n729_468 n729_711

private theorem n81_63 : Solves topDown 1944 1527 :=
  split n243_63 n243_144 n243_225

private theorem n27_9 : Solves topDown 648 231 :=
  split n81_9 n81_36 n81_63

private theorem n243_18 : Solves topDown 5832 447 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_99 : Solves topDown 52488 2391 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_828 : Solves topDown 52488 19887 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1557 : Solves topDown 157464 37383 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3744 : Solves topDown 157464 89871 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5931 : Solves topDown 157464 142359 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_1557 : Solves topDown 52488 37383 :=
  split n6561_1557 n6561_3744 n6561_5931

private theorem n729_99 : Solves topDown 17496 2391 :=
  split n2187_99 n2187_828 n2187_1557

private theorem n729_342 : Solves topDown 17496 8223 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_585 : Solves topDown 52488 14055 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1314 : Solves topDown 52488 31551 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_2043 : Solves topDown 157464 49047 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_4230 : Solves topDown 472392 101535 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_10791 : Solves topDown 472392 258999 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n19683_17352 : Solves topDown 472392 416463 :=
  leaf [.U,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I] (by decide +kernel)

private theorem n6561_4230 : Solves topDown 157464 101535 :=
  split n19683_4230 n19683_10791 n19683_17352

private theorem n6561_6417 : Solves topDown 157464 154023 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2043 : Solves topDown 52488 49047 :=
  split n6561_2043 n6561_4230 n6561_6417

private theorem n729_585 : Solves topDown 17496 14055 :=
  split n2187_585 n2187_1314 n2187_2043

private theorem n243_99 : Solves topDown 5832 2391 :=
  split n729_99 n729_342 n729_585

private theorem n729_180 : Solves topDown 17496 4335 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_423 : Solves topDown 52488 10167 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1152 : Solves topDown 157464 27663 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3339 : Solves topDown 157464 80151 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_5526 : Solves topDown 472392 132639 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_12087 : Solves topDown 472392 290103 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n19683_18648 : Solves topDown 472392 447567 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5526 : Solves topDown 157464 132639 :=
  split n19683_5526 n19683_12087 n19683_18648

private theorem n2187_1152 : Solves topDown 52488 27663 :=
  split n6561_1152 n6561_3339 n6561_5526

private theorem n2187_1881 : Solves topDown 52488 45159 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_423 : Solves topDown 17496 10167 :=
  split n2187_423 n2187_1152 n2187_1881

private theorem n729_666 : Solves topDown 17496 15999 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_180 : Solves topDown 5832 4335 :=
  split n729_180 n729_423 n729_666

private theorem n81_18 : Solves topDown 1944 447 :=
  split n243_18 n243_99 n243_180

private theorem n6561_45 : Solves topDown 157464 1095 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2232 : Solves topDown 157464 53583 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4419 : Solves topDown 157464 106071 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_45 : Solves topDown 52488 1095 :=
  split n6561_45 n6561_2232 n6561_4419

private theorem n2187_774 : Solves topDown 52488 18591 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1503 : Solves topDown 52488 36087 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_45 : Solves topDown 17496 1095 :=
  split n2187_45 n2187_774 n2187_1503

private theorem n729_288 : Solves topDown 17496 6927 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_531 : Solves topDown 17496 12759 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_45 : Solves topDown 5832 1095 :=
  split n729_45 n729_288 n729_531

private theorem n729_126 : Solves topDown 17496 3039 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_369 : Solves topDown 52488 8871 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1098 : Solves topDown 52488 26367 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1827 : Solves topDown 52488 43863 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_369 : Solves topDown 17496 8871 :=
  split n2187_369 n2187_1098 n2187_1827

private theorem n2187_612 : Solves topDown 52488 14703 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1341 : Solves topDown 52488 32199 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2070 : Solves topDown 157464 49695 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4257 : Solves topDown 157464 102183 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_6444 : Solves topDown 157464 154671 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2070 : Solves topDown 52488 49695 :=
  split n6561_2070 n6561_4257 n6561_6444

private theorem n729_612 : Solves topDown 17496 14703 :=
  split n2187_612 n2187_1341 n2187_2070

private theorem n243_126 : Solves topDown 5832 3039 :=
  split n729_126 n729_369 n729_612

private theorem n243_207 : Solves topDown 5832 4983 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_45 : Solves topDown 1944 1095 :=
  split n243_45 n243_126 n243_207

private theorem n2187_72 : Solves topDown 52488 1743 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_801 : Solves topDown 157464 19239 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n6561_2988 : Solves topDown 157464 71727 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_5175 : Solves topDown 157464 124215 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_801 : Solves topDown 52488 19239 :=
  split n6561_801 n6561_2988 n6561_5175

private theorem n6561_1530 : Solves topDown 157464 36735 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3717 : Solves topDown 157464 89223 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n6561_5904 : Solves topDown 157464 141711 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n2187_1530 : Solves topDown 52488 36735 :=
  split n6561_1530 n6561_3717 n6561_5904

private theorem n729_72 : Solves topDown 17496 1743 :=
  split n2187_72 n2187_801 n2187_1530

private theorem n2187_315 : Solves topDown 52488 7575 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1044 : Solves topDown 52488 25071 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1773 : Solves topDown 52488 42567 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_315 : Solves topDown 17496 7575 :=
  split n2187_315 n2187_1044 n2187_1773

private theorem n2187_558 : Solves topDown 52488 13407 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1287 : Solves topDown 52488 30903 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2016 : Solves topDown 52488 48399 :=
  leaf [.U,.E,.I,.I,.U,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n729_558 : Solves topDown 17496 13407 :=
  split n2187_558 n2187_1287 n2187_2016

private theorem n243_72 : Solves topDown 5832 1743 :=
  split n729_72 n729_315 n729_558

private theorem n729_153 : Solves topDown 17496 3687 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_396 : Solves topDown 17496 9519 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_639 : Solves topDown 17496 15351 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_153 : Solves topDown 5832 3687 :=
  split n729_153 n729_396 n729_639

private theorem n729_234 : Solves topDown 17496 5631 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_477 : Solves topDown 17496 11463 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_720 : Solves topDown 52488 17295 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1449 : Solves topDown 157464 34791 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3636 : Solves topDown 157464 87279 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5823 : Solves topDown 157464 139767 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1449 : Solves topDown 52488 34791 :=
  split n6561_1449 n6561_3636 n6561_5823

private theorem n6561_2178 : Solves topDown 157464 52287 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_4365 : Solves topDown 157464 104775 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6552 : Solves topDown 157464 157263 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_2178 : Solves topDown 52488 52287 :=
  split n6561_2178 n6561_4365 n6561_6552

private theorem n729_720 : Solves topDown 17496 17295 :=
  split n2187_720 n2187_1449 n2187_2178

private theorem n243_234 : Solves topDown 5832 5631 :=
  split n729_234 n729_477 n729_720

private theorem n81_72 : Solves topDown 1944 1743 :=
  split n243_72 n243_153 n243_234

private theorem n27_18 : Solves topDown 648 447 :=
  split n81_18 n81_45 n81_72

private theorem n9_0 : Solves topDown 216 15 :=
  split n27_0 n27_9 n27_18

private theorem n2187_3 : Solves topDown 52488 87 :=
  leaf [.U,.E,.I,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_732 : Solves topDown 157464 17583 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_2919 : Solves topDown 157464 70071 :=
  leaf [.U,.E,.I,.I,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_5106 : Solves topDown 157464 122559 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_732 : Solves topDown 52488 17583 :=
  split n6561_732 n6561_2919 n6561_5106

private theorem n2187_1461 : Solves topDown 52488 35079 :=
  leaf [.U,.E,.I,.I,.I,.E,.E,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_3 : Solves topDown 17496 87 :=
  split n2187_3 n2187_732 n2187_1461

private theorem n729_246 : Solves topDown 17496 5919 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_489 : Solves topDown 17496 11751 :=
  leaf [.U,.E,.I,.I,.I,.E,.I,.I,.E,.I,.I] (by decide +kernel)

private theorem n243_3 : Solves topDown 5832 87 :=
  split n729_3 n729_246 n729_489

private theorem n729_84 : Solves topDown 17496 2031 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_327 : Solves topDown 52488 7863 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_1056 : Solves topDown 157464 25359 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3243 : Solves topDown 157464 77847 :=
  leaf [.U,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5430 : Solves topDown 157464 130335 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1056 : Solves topDown 52488 25359 :=
  split n6561_1056 n6561_3243 n6561_5430

private theorem n2187_1785 : Solves topDown 52488 42855 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_327 : Solves topDown 17496 7863 :=
  split n2187_327 n2187_1056 n2187_1785

private theorem n729_570 : Solves topDown 17496 13695 :=
  leaf [.U,.E,.I,.I,.I,.E,.Z,.O,.H,.H] (by decide +kernel)

private theorem n243_84 : Solves topDown 5832 2031 :=
  split n729_84 n729_327 n729_570

private theorem n243_165 : Solves topDown 5832 3975 :=
  leaf [.U,.E,.I,.I,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n81_3 : Solves topDown 1944 87 :=
  split n243_3 n243_84 n243_165

private theorem n6561_30 : Solves topDown 157464 735 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2217 : Solves topDown 157464 53223 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4404 : Solves topDown 157464 105711 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_30 : Solves topDown 52488 735 :=
  split n6561_30 n6561_2217 n6561_4404

private theorem n2187_759 : Solves topDown 52488 18231 :=
  leaf [.U,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1488 : Solves topDown 157464 35727 :=
  leaf [.U,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3675 : Solves topDown 157464 88215 :=
  leaf [.U,.E,.I,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5862 : Solves topDown 157464 140703 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1488 : Solves topDown 52488 35727 :=
  split n6561_1488 n6561_3675 n6561_5862

private theorem n729_30 : Solves topDown 17496 735 :=
  split n2187_30 n2187_759 n2187_1488

private theorem n2187_273 : Solves topDown 52488 6567 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1002 : Solves topDown 52488 24063 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1731 : Solves topDown 52488 41559 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_273 : Solves topDown 17496 6567 :=
  split n2187_273 n2187_1002 n2187_1731

private theorem n2187_516 : Solves topDown 52488 12399 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1245 : Solves topDown 52488 29895 :=
  leaf [.U,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1974 : Solves topDown 52488 47391 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_516 : Solves topDown 17496 12399 :=
  split n2187_516 n2187_1245 n2187_1974

private theorem n243_30 : Solves topDown 5832 735 :=
  split n729_30 n729_273 n729_516

private theorem n2187_111 : Solves topDown 52488 2679 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_840 : Solves topDown 52488 20175 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1569 : Solves topDown 52488 37671 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n729_111 : Solves topDown 17496 2679 :=
  split n2187_111 n2187_840 n2187_1569

private theorem n2187_354 : Solves topDown 52488 8511 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1083 : Solves topDown 52488 26007 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1812 : Solves topDown 52488 43503 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_354 : Solves topDown 17496 8511 :=
  split n2187_354 n2187_1083 n2187_1812

private theorem n6561_597 : Solves topDown 157464 14343 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2784 : Solves topDown 157464 66831 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4971 : Solves topDown 157464 119319 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_597 : Solves topDown 52488 14343 :=
  split n6561_597 n6561_2784 n6561_4971

private theorem n2187_1326 : Solves topDown 52488 31839 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2055 : Solves topDown 157464 49335 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4242 : Solves topDown 157464 101823 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6429 : Solves topDown 157464 154311 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.I,.I,.E,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_2055 : Solves topDown 52488 49335 :=
  split n6561_2055 n6561_4242 n6561_6429

private theorem n729_597 : Solves topDown 17496 14343 :=
  split n2187_597 n2187_1326 n2187_2055

private theorem n243_111 : Solves topDown 5832 2679 :=
  split n729_111 n729_354 n729_597

private theorem n729_192 : Solves topDown 17496 4623 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_435 : Solves topDown 52488 10455 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1164 : Solves topDown 52488 27951 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1893 : Solves topDown 52488 45447 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_435 : Solves topDown 17496 10455 :=
  split n2187_435 n2187_1164 n2187_1893

private theorem n729_678 : Solves topDown 17496 16287 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_192 : Solves topDown 5832 4623 :=
  split n729_192 n729_435 n729_678

private theorem n81_30 : Solves topDown 1944 735 :=
  split n243_30 n243_111 n243_192

private theorem n6561_57 : Solves topDown 157464 1383 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_2244 : Solves topDown 157464 53871 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4431 : Solves topDown 157464 106359 :=
  leaf [.U,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_57 : Solves topDown 52488 1383 :=
  split n6561_57 n6561_2244 n6561_4431

private theorem n6561_786 : Solves topDown 157464 18879 :=
  leaf [.U,.E,.I,.I,.U,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2973 : Solves topDown 157464 71367 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5160 : Solves topDown 157464 123855 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n2187_786 : Solves topDown 52488 18879 :=
  split n6561_786 n6561_2973 n6561_5160

private theorem n2187_1515 : Solves topDown 52488 36375 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_57 : Solves topDown 17496 1383 :=
  split n2187_57 n2187_786 n2187_1515

private theorem n2187_300 : Solves topDown 52488 7215 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1029 : Solves topDown 52488 24711 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1758 : Solves topDown 52488 42207 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_300 : Solves topDown 17496 7215 :=
  split n2187_300 n2187_1029 n2187_1758

private theorem n729_543 : Solves topDown 17496 13047 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_57 : Solves topDown 5832 1383 :=
  split n729_57 n729_300 n729_543

private theorem n729_138 : Solves topDown 17496 3327 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_381 : Solves topDown 17496 9159 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_624 : Solves topDown 17496 14991 :=
  leaf [.U,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_138 : Solves topDown 5832 3327 :=
  split n729_138 n729_381 n729_624

private theorem n729_219 : Solves topDown 17496 5271 :=
  leaf [.U,.E,.I,.I,.I,.E,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n729_462 : Solves topDown 17496 11103 :=
  leaf [.U,.E,.I,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_705 : Solves topDown 52488 16935 :=
  leaf [.U,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1434 : Solves topDown 52488 34431 :=
  leaf [.U,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2163 : Solves topDown 52488 51927 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_705 : Solves topDown 17496 16935 :=
  split n2187_705 n2187_1434 n2187_2163

private theorem n243_219 : Solves topDown 5832 5271 :=
  split n729_219 n729_462 n729_705

private theorem n81_57 : Solves topDown 1944 1383 :=
  split n243_57 n243_138 n243_219

private theorem n27_3 : Solves topDown 648 87 :=
  split n81_3 n81_30 n81_57

private theorem n27_12 : Solves topDown 648 303 :=
  leaf [.U,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n6561_21 : Solves topDown 157464 519 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.I,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2208 : Solves topDown 157464 53007 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4395 : Solves topDown 157464 105495 :=
  leaf [.U,.E,.I,.I,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_21 : Solves topDown 52488 519 :=
  split n6561_21 n6561_2208 n6561_4395

private theorem n2187_750 : Solves topDown 52488 18015 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1479 : Solves topDown 52488 35511 :=
  leaf [.U,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_21 : Solves topDown 17496 519 :=
  split n2187_21 n2187_750 n2187_1479

private theorem n2187_264 : Solves topDown 52488 6351 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_993 : Solves topDown 52488 23847 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1722 : Solves topDown 157464 41343 :=
  leaf [.U,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3909 : Solves topDown 157464 93831 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_6096 : Solves topDown 157464 146319 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H] (by decide +kernel)

private theorem n2187_1722 : Solves topDown 52488 41343 :=
  split n6561_1722 n6561_3909 n6561_6096

private theorem n729_264 : Solves topDown 17496 6351 :=
  split n2187_264 n2187_993 n2187_1722

private theorem n729_507 : Solves topDown 17496 12183 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_21 : Solves topDown 5832 519 :=
  split n729_21 n729_264 n729_507

private theorem n6561_102 : Solves topDown 157464 2463 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2289 : Solves topDown 157464 54951 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.O,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_4476 : Solves topDown 472392 107439 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n19683_11037 : Solves topDown 472392 264903 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_17598 : Solves topDown 472392 422367 :=
  leaf [.U,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4476 : Solves topDown 157464 107439 :=
  split n19683_4476 n19683_11037 n19683_17598

private theorem n2187_102 : Solves topDown 52488 2463 :=
  split n6561_102 n6561_2289 n6561_4476

private theorem n2187_831 : Solves topDown 52488 19959 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1560 : Solves topDown 52488 37455 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_102 : Solves topDown 17496 2463 :=
  split n2187_102 n2187_831 n2187_1560

private theorem n19683_345 : Solves topDown 472392 8295 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_6906 : Solves topDown 472392 165759 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n19683_13467 : Solves topDown 472392 323223 :=
  leaf [.U,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_345 : Solves topDown 157464 8295 :=
  split n19683_345 n19683_6906 n19683_13467

private theorem n6561_2532 : Solves topDown 157464 60783 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_4719 : Solves topDown 157464 113271 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_345 : Solves topDown 52488 8295 :=
  split n6561_345 n6561_2532 n6561_4719

private theorem n2187_1074 : Solves topDown 52488 25791 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1803 : Solves topDown 52488 43287 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_345 : Solves topDown 17496 8295 :=
  split n2187_345 n2187_1074 n2187_1803

private theorem n729_588 : Solves topDown 17496 14127 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_102 : Solves topDown 5832 2463 :=
  split n729_102 n729_345 n729_588

private theorem n729_183 : Solves topDown 17496 4407 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_426 : Solves topDown 17496 10239 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_669 : Solves topDown 52488 16071 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1398 : Solves topDown 52488 33567 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2127 : Solves topDown 52488 51063 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_669 : Solves topDown 17496 16071 :=
  split n2187_669 n2187_1398 n2187_2127

private theorem n243_183 : Solves topDown 5832 4407 :=
  split n729_183 n729_426 n729_669

private theorem n81_21 : Solves topDown 1944 519 :=
  split n243_21 n243_102 n243_183

private theorem n729_48 : Solves topDown 17496 1167 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_291 : Solves topDown 17496 6999 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_534 : Solves topDown 17496 12831 :=
  leaf [.U,.E,.I,.I,.U,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_48 : Solves topDown 5832 1167 :=
  split n729_48 n729_291 n729_534

private theorem n729_129 : Solves topDown 17496 3111 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_372 : Solves topDown 17496 8943 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_615 : Solves topDown 17496 14775 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_129 : Solves topDown 5832 3111 :=
  split n729_129 n729_372 n729_615

private theorem n729_210 : Solves topDown 17496 5055 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_453 : Solves topDown 52488 10887 :=
  leaf [.U,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1182 : Solves topDown 157464 28383 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3369 : Solves topDown 157464 80871 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5556 : Solves topDown 157464 133359 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1182 : Solves topDown 52488 28383 :=
  split n6561_1182 n6561_3369 n6561_5556

private theorem n2187_1911 : Solves topDown 52488 45879 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_453 : Solves topDown 17496 10887 :=
  split n2187_453 n2187_1182 n2187_1911

private theorem n6561_696 : Solves topDown 157464 16719 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_2883 : Solves topDown 157464 69207 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5070 : Solves topDown 157464 121695 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_696 : Solves topDown 52488 16719 :=
  split n6561_696 n6561_2883 n6561_5070

private theorem n2187_1425 : Solves topDown 52488 34215 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2154 : Solves topDown 52488 51711 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_696 : Solves topDown 17496 16719 :=
  split n2187_696 n2187_1425 n2187_2154

private theorem n243_210 : Solves topDown 5832 5055 :=
  split n729_210 n729_453 n729_696

private theorem n81_48 : Solves topDown 1944 1167 :=
  split n243_48 n243_129 n243_210

private theorem n81_75 : Solves topDown 1944 1815 :=
  leaf [.U,.E,.I,.Z,.H,.H] (by decide +kernel)

private theorem n27_21 : Solves topDown 648 519 :=
  split n81_21 n81_48 n81_75

private theorem n9_3 : Solves topDown 216 87 :=
  split n27_3 n27_12 n27_21

private theorem n243_6 : Solves topDown 5832 159 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_87 : Solves topDown 17496 2103 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_330 : Solves topDown 17496 7935 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_573 : Solves topDown 17496 13767 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.I,.E,.I,.I] (by decide +kernel)

private theorem n243_87 : Solves topDown 5832 2103 :=
  split n729_87 n729_330 n729_573

private theorem n729_168 : Solves topDown 17496 4047 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_411 : Solves topDown 17496 9879 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_654 : Solves topDown 17496 15711 :=
  leaf [.U,.E,.I,.I,.E,.I,.Z,.H,.H] (by decide +kernel)

private theorem n243_168 : Solves topDown 5832 4047 :=
  split n729_168 n729_411 n729_654

private theorem n81_6 : Solves topDown 1944 159 :=
  split n243_6 n243_87 n243_168

private theorem n2187_33 : Solves topDown 52488 807 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_762 : Solves topDown 52488 18303 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1491 : Solves topDown 52488 35799 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_33 : Solves topDown 17496 807 :=
  split n2187_33 n2187_762 n2187_1491

private theorem n6561_276 : Solves topDown 157464 6639 :=
  leaf [.U,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_2463 : Solves topDown 157464 59127 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4650 : Solves topDown 157464 111615 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_276 : Solves topDown 52488 6639 :=
  split n6561_276 n6561_2463 n6561_4650

private theorem n2187_1005 : Solves topDown 52488 24135 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n2187_1734 : Solves topDown 52488 41631 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_276 : Solves topDown 17496 6639 :=
  split n2187_276 n2187_1005 n2187_1734

private theorem n729_519 : Solves topDown 17496 12471 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_33 : Solves topDown 5832 807 :=
  split n729_33 n729_276 n729_519

private theorem n243_114 : Solves topDown 5832 2751 :=
  leaf [.U,.E,.I,.I,.E,.Z,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_195 : Solves topDown 17496 4695 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_438 : Solves topDown 52488 10527 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1167 : Solves topDown 52488 28023 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1896 : Solves topDown 52488 45519 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.I,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_438 : Solves topDown 17496 10527 :=
  split n2187_438 n2187_1167 n2187_1896

private theorem n2187_681 : Solves topDown 52488 16359 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_1410 : Solves topDown 157464 33855 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_3597 : Solves topDown 157464 86343 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5784 : Solves topDown 157464 138831 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1410 : Solves topDown 52488 33855 :=
  split n6561_1410 n6561_3597 n6561_5784

private theorem n2187_2139 : Solves topDown 52488 51351 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_681 : Solves topDown 17496 16359 :=
  split n2187_681 n2187_1410 n2187_2139

private theorem n243_195 : Solves topDown 5832 4695 :=
  split n729_195 n729_438 n729_681

private theorem n81_33 : Solves topDown 1944 807 :=
  split n243_33 n243_114 n243_195

private theorem n2187_60 : Solves topDown 52488 1455 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_789 : Solves topDown 52488 18951 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_1518 : Solves topDown 157464 36447 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3705 : Solves topDown 157464 88935 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.H,.H] (by decide +kernel)

private theorem n6561_5892 : Solves topDown 157464 141423 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1518 : Solves topDown 52488 36447 :=
  split n6561_1518 n6561_3705 n6561_5892

private theorem n729_60 : Solves topDown 17496 1455 :=
  split n2187_60 n2187_789 n2187_1518

private theorem n729_303 : Solves topDown 17496 7287 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n2187_546 : Solves topDown 52488 13119 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1275 : Solves topDown 157464 30615 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3462 : Solves topDown 157464 83103 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5649 : Solves topDown 157464 135591 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1275 : Solves topDown 52488 30615 :=
  split n6561_1275 n6561_3462 n6561_5649

private theorem n2187_2004 : Solves topDown 52488 48111 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_546 : Solves topDown 17496 13119 :=
  split n2187_546 n2187_1275 n2187_2004

private theorem n243_60 : Solves topDown 5832 1455 :=
  split n729_60 n729_303 n729_546

private theorem n2187_141 : Solves topDown 52488 3399 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n2187_870 : Solves topDown 52488 20895 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1599 : Solves topDown 52488 38391 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_141 : Solves topDown 17496 3399 :=
  split n2187_141 n2187_870 n2187_1599

private theorem n2187_384 : Solves topDown 52488 9231 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.H,.H] (by decide +kernel)

private theorem n2187_1113 : Solves topDown 52488 26727 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1842 : Solves topDown 52488 44223 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_384 : Solves topDown 17496 9231 :=
  split n2187_384 n2187_1113 n2187_1842

private theorem n2187_627 : Solves topDown 52488 15063 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H] (by decide +kernel)

private theorem n2187_1356 : Solves topDown 52488 32559 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2085 : Solves topDown 52488 50055 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_627 : Solves topDown 17496 15063 :=
  split n2187_627 n2187_1356 n2187_2085

private theorem n243_141 : Solves topDown 5832 3399 :=
  split n729_141 n729_384 n729_627

private theorem n2187_222 : Solves topDown 52488 5343 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.E,.I,.I,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_951 : Solves topDown 157464 22839 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.H,.H] (by decide +kernel)

private theorem n6561_3138 : Solves topDown 157464 75327 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n6561_5325 : Solves topDown 157464 127815 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_951 : Solves topDown 52488 22839 :=
  split n6561_951 n6561_3138 n6561_5325

private theorem n19683_1680 : Solves topDown 472392 40335 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_8241 : Solves topDown 472392 197799 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_14802 : Solves topDown 472392 355263 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_1680 : Solves topDown 157464 40335 :=
  split n19683_1680 n19683_8241 n19683_14802

private theorem n6561_3867 : Solves topDown 157464 92823 :=
  leaf [.U,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_6054 : Solves topDown 472392 145311 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_12615 : Solves topDown 472392 302775 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_19176 : Solves topDown 472392 460239 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_6054 : Solves topDown 157464 145311 :=
  split n19683_6054 n19683_12615 n19683_19176

private theorem n2187_1680 : Solves topDown 52488 40335 :=
  split n6561_1680 n6561_3867 n6561_6054

private theorem n729_222 : Solves topDown 17496 5343 :=
  split n2187_222 n2187_951 n2187_1680

private theorem n19683_465 : Solves topDown 472392 11175 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_7026 : Solves topDown 472392 168639 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n19683_13587 : Solves topDown 472392 326103 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_465 : Solves topDown 157464 11175 :=
  split n19683_465 n19683_7026 n19683_13587

private theorem n6561_2652 : Solves topDown 157464 63663 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4839 : Solves topDown 157464 116151 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.H,.H] (by decide +kernel)

private theorem n2187_465 : Solves topDown 52488 11175 :=
  split n6561_465 n6561_2652 n6561_4839

private theorem n2187_1194 : Solves topDown 52488 28671 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n2187_1923 : Solves topDown 52488 46167 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_465 : Solves topDown 17496 11175 :=
  split n2187_465 n2187_1194 n2187_1923

private theorem n729_708 : Solves topDown 17496 17007 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_222 : Solves topDown 5832 5343 :=
  split n729_222 n729_465 n729_708

private theorem n81_60 : Solves topDown 1944 1455 :=
  split n243_60 n243_141 n243_222

private theorem n27_6 : Solves topDown 648 159 :=
  split n81_6 n81_33 n81_60

private theorem n6561_15 : Solves topDown 157464 375 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2202 : Solves topDown 157464 52863 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_4389 : Solves topDown 157464 105351 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n2187_15 : Solves topDown 52488 375 :=
  split n6561_15 n6561_2202 n6561_4389

private theorem n2187_744 : Solves topDown 52488 17871 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_1473 : Solves topDown 157464 35367 :=
  leaf [.U,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n6561_3660 : Solves topDown 157464 87855 :=
  leaf [.U,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n6561_5847 : Solves topDown 157464 140343 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1473 : Solves topDown 52488 35367 :=
  split n6561_1473 n6561_3660 n6561_5847

private theorem n729_15 : Solves topDown 17496 375 :=
  split n2187_15 n2187_744 n2187_1473

private theorem n729_258 : Solves topDown 17496 6207 :=
  leaf [.U,.E,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n729_501 : Solves topDown 17496 12039 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_15 : Solves topDown 5832 375 :=
  split n729_15 n729_258 n729_501

private theorem n2187_96 : Solves topDown 52488 2319 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_825 : Solves topDown 157464 19815 :=
  leaf [.U,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.O,.H] (by decide +kernel)

private theorem n6561_3012 : Solves topDown 157464 72303 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H] (by decide +kernel)

private theorem n6561_5199 : Solves topDown 157464 124791 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_825 : Solves topDown 52488 19815 :=
  split n6561_825 n6561_3012 n6561_5199

private theorem n2187_1554 : Solves topDown 52488 37311 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_96 : Solves topDown 17496 2319 :=
  split n2187_96 n2187_825 n2187_1554

private theorem n2187_339 : Solves topDown 52488 8151 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1068 : Solves topDown 52488 25647 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1797 : Solves topDown 52488 43143 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_339 : Solves topDown 17496 8151 :=
  split n2187_339 n2187_1068 n2187_1797

private theorem n2187_582 : Solves topDown 52488 13983 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1311 : Solves topDown 52488 31479 :=
  leaf [.U,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n2187_2040 : Solves topDown 52488 48975 :=
  leaf [.U,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H] (by decide +kernel)

private theorem n729_582 : Solves topDown 17496 13983 :=
  split n2187_582 n2187_1311 n2187_2040

private theorem n243_96 : Solves topDown 5832 2319 :=
  split n729_96 n729_339 n729_582

private theorem n2187_177 : Solves topDown 52488 4263 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n2187_906 : Solves topDown 52488 21759 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1635 : Solves topDown 52488 39255 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_177 : Solves topDown 17496 4263 :=
  split n2187_177 n2187_906 n2187_1635

private theorem n2187_420 : Solves topDown 52488 10095 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.Z,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_1149 : Solves topDown 157464 27591 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3336 : Solves topDown 157464 80079 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n6561_5523 : Solves topDown 157464 132567 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1149 : Solves topDown 52488 27591 :=
  split n6561_1149 n6561_3336 n6561_5523

private theorem n2187_1878 : Solves topDown 52488 45087 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H] (by decide +kernel)

private theorem n729_420 : Solves topDown 17496 10095 :=
  split n2187_420 n2187_1149 n2187_1878

private theorem n2187_663 : Solves topDown 52488 15927 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n2187_1392 : Solves topDown 52488 33423 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2121 : Solves topDown 52488 50919 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n729_663 : Solves topDown 17496 15927 :=
  split n2187_663 n2187_1392 n2187_2121

private theorem n243_177 : Solves topDown 5832 4263 :=
  split n729_177 n729_420 n729_663

private theorem n81_15 : Solves topDown 1944 375 :=
  split n243_15 n243_96 n243_177

private theorem n729_42 : Solves topDown 17496 1023 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_285 : Solves topDown 17496 6855 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n2187_528 : Solves topDown 52488 12687 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n2187_1257 : Solves topDown 52488 30183 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1986 : Solves topDown 52488 47679 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_528 : Solves topDown 17496 12687 :=
  split n2187_528 n2187_1257 n2187_1986

private theorem n243_42 : Solves topDown 5832 1023 :=
  split n729_42 n729_285 n729_528

private theorem n2187_123 : Solves topDown 52488 2967 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H] (by decide +kernel)

private theorem n2187_852 : Solves topDown 52488 20463 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1581 : Solves topDown 52488 37959 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n729_123 : Solves topDown 17496 2967 :=
  split n2187_123 n2187_852 n2187_1581

private theorem n729_366 : Solves topDown 17496 8799 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n6561_609 : Solves topDown 157464 14631 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n6561_2796 : Solves topDown 157464 67119 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n6561_4983 : Solves topDown 157464 119607 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.I,.I,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n2187_609 : Solves topDown 52488 14631 :=
  split n6561_609 n6561_2796 n6561_4983

private theorem n2187_1338 : Solves topDown 52488 32127 :=
  leaf [.U,.E,.I,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2067 : Solves topDown 52488 49623 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_609 : Solves topDown 17496 14631 :=
  split n2187_609 n2187_1338 n2187_2067

private theorem n243_123 : Solves topDown 5832 2967 :=
  split n729_123 n729_366 n729_609

private theorem n729_204 : Solves topDown 17496 4911 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n729_447 : Solves topDown 17496 10743 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_690 : Solves topDown 157464 16575 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n19683_2877 : Solves topDown 472392 69063 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n19683_9438 : Solves topDown 472392 226527 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n19683_15999 : Solves topDown 472392 383991 :=
  leaf [.U,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n6561_2877 : Solves topDown 157464 69063 :=
  split n19683_2877 n19683_9438 n19683_15999

private theorem n6561_5064 : Solves topDown 157464 121551 :=
  leaf [.U,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n2187_690 : Solves topDown 52488 16575 :=
  split n6561_690 n6561_2877 n6561_5064

private theorem n2187_1419 : Solves topDown 52488 34071 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2148 : Solves topDown 157464 51567 :=
  leaf [.U,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n6561_4335 : Solves topDown 157464 104055 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_6522 : Solves topDown 157464 156543 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n2187_2148 : Solves topDown 52488 51567 :=
  split n6561_2148 n6561_4335 n6561_6522

private theorem n729_690 : Solves topDown 17496 16575 :=
  split n2187_690 n2187_1419 n2187_2148

private theorem n243_204 : Solves topDown 5832 4911 :=
  split n729_204 n729_447 n729_690

private theorem n81_42 : Solves topDown 1944 1023 :=
  split n243_42 n243_123 n243_204

private theorem n6561_69 : Solves topDown 157464 1671 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H] (by decide +kernel)

private theorem n6561_2256 : Solves topDown 157464 54159 :=
  leaf [.U,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n6561_4443 : Solves topDown 157464 106647 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n2187_69 : Solves topDown 52488 1671 :=
  split n6561_69 n6561_2256 n6561_4443

private theorem n2187_798 : Solves topDown 52488 19167 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n2187_1527 : Solves topDown 52488 36663 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_69 : Solves topDown 17496 1671 :=
  split n2187_69 n2187_798 n2187_1527

private theorem n2187_312 : Solves topDown 52488 7503 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n2187_1041 : Solves topDown 52488 24999 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n2187_1770 : Solves topDown 52488 42495 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_312 : Solves topDown 17496 7503 :=
  split n2187_312 n2187_1041 n2187_1770

private theorem n6561_555 : Solves topDown 157464 13335 :=
  leaf [.U,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.Z,.H,.I,.I] (by decide +kernel)

private theorem n6561_2742 : Solves topDown 157464 65823 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4929 : Solves topDown 157464 118311 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n2187_555 : Solves topDown 52488 13335 :=
  split n6561_555 n6561_2742 n6561_4929

private theorem n6561_1284 : Solves topDown 157464 30831 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n6561_3471 : Solves topDown 157464 83319 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n6561_5658 : Solves topDown 157464 135807 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.I,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1284 : Solves topDown 52488 30831 :=
  split n6561_1284 n6561_3471 n6561_5658

private theorem n2187_2013 : Solves topDown 52488 48327 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n729_555 : Solves topDown 17496 13335 :=
  split n2187_555 n2187_1284 n2187_2013

private theorem n243_69 : Solves topDown 5832 1671 :=
  split n729_69 n729_312 n729_555

private theorem n729_150 : Solves topDown 17496 3615 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_393 : Solves topDown 17496 9447 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n2187_636 : Solves topDown 52488 15279 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1365 : Solves topDown 52488 32775 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_2094 : Solves topDown 157464 50271 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H] (by decide +kernel)

private theorem n6561_4281 : Solves topDown 157464 102759 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n19683_6468 : Solves topDown 472392 155247 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n19683_13029 : Solves topDown 472392 312711 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.I] (by decide +kernel)

private theorem n19683_19590 : Solves topDown 472392 470175 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n6561_6468 : Solves topDown 157464 155247 :=
  split n19683_6468 n19683_13029 n19683_19590

private theorem n2187_2094 : Solves topDown 52488 50271 :=
  split n6561_2094 n6561_4281 n6561_6468

private theorem n729_636 : Solves topDown 17496 15279 :=
  split n2187_636 n2187_1365 n2187_2094

private theorem n243_150 : Solves topDown 5832 3615 :=
  split n729_150 n729_393 n729_636

private theorem n2187_231 : Solves topDown 52488 5559 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_960 : Solves topDown 52488 23055 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1689 : Solves topDown 52488 40551 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_231 : Solves topDown 17496 5559 :=
  split n2187_231 n2187_960 n2187_1689

private theorem n2187_474 : Solves topDown 52488 11391 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H] (by decide +kernel)

private theorem n2187_1203 : Solves topDown 52488 28887 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1932 : Solves topDown 52488 46383 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n729_474 : Solves topDown 17496 11391 :=
  split n2187_474 n2187_1203 n2187_1932

private theorem n2187_717 : Solves topDown 52488 17223 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1446 : Solves topDown 52488 34719 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2175 : Solves topDown 52488 52215 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_717 : Solves topDown 17496 17223 :=
  split n2187_717 n2187_1446 n2187_2175

private theorem n243_231 : Solves topDown 5832 5559 :=
  split n729_231 n729_474 n729_717

private theorem n81_69 : Solves topDown 1944 1671 :=
  split n243_69 n243_150 n243_231

private theorem n27_15 : Solves topDown 648 375 :=
  split n81_15 n81_42 n81_69

private theorem n729_24 : Solves topDown 17496 591 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_267 : Solves topDown 52488 6423 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_996 : Solves topDown 52488 23919 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_1725 : Solves topDown 52488 41415 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_267 : Solves topDown 17496 6423 :=
  split n2187_267 n2187_996 n2187_1725

private theorem n2187_510 : Solves topDown 52488 12255 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1239 : Solves topDown 52488 29751 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1968 : Solves topDown 52488 47247 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n729_510 : Solves topDown 17496 12255 :=
  split n2187_510 n2187_1239 n2187_1968

private theorem n243_24 : Solves topDown 5832 591 :=
  split n729_24 n729_267 n729_510

private theorem n6561_105 : Solves topDown 157464 2535 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2292 : Solves topDown 157464 55023 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4479 : Solves topDown 157464 107511 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_105 : Solves topDown 52488 2535 :=
  split n6561_105 n6561_2292 n6561_4479

private theorem n2187_834 : Solves topDown 52488 20031 :=
  leaf [.U,.E,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1563 : Solves topDown 52488 37527 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_105 : Solves topDown 17496 2535 :=
  split n2187_105 n2187_834 n2187_1563

private theorem n729_348 : Solves topDown 17496 8367 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_591 : Solves topDown 52488 14199 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1320 : Solves topDown 52488 31695 :=
  leaf [.U,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2049 : Solves topDown 52488 49191 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_591 : Solves topDown 17496 14199 :=
  split n2187_591 n2187_1320 n2187_2049

private theorem n243_105 : Solves topDown 5832 2535 :=
  split n729_105 n729_348 n729_591

private theorem n2187_186 : Solves topDown 52488 4479 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_915 : Solves topDown 52488 21975 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1644 : Solves topDown 52488 39471 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_186 : Solves topDown 17496 4479 :=
  split n2187_186 n2187_915 n2187_1644

private theorem n2187_429 : Solves topDown 52488 10311 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1158 : Solves topDown 157464 27807 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.Z,.H,.I] (by decide +kernel)

private theorem n6561_3345 : Solves topDown 157464 80295 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5532 : Solves topDown 157464 132783 :=
  leaf [.U,.E,.I,.E,.E,.I,.I,.E,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_1158 : Solves topDown 52488 27807 :=
  split n6561_1158 n6561_3345 n6561_5532

private theorem n2187_1887 : Solves topDown 52488 45303 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_429 : Solves topDown 17496 10311 :=
  split n2187_429 n2187_1158 n2187_1887

private theorem n2187_672 : Solves topDown 52488 16143 :=
  leaf [.U,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n6561_1401 : Solves topDown 157464 33639 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3588 : Solves topDown 157464 86127 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5775 : Solves topDown 157464 138615 :=
  leaf [.U,.E,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1401 : Solves topDown 52488 33639 :=
  split n6561_1401 n6561_3588 n6561_5775

private theorem n2187_2130 : Solves topDown 52488 51135 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_672 : Solves topDown 17496 16143 :=
  split n2187_672 n2187_1401 n2187_2130

private theorem n243_186 : Solves topDown 5832 4479 :=
  split n729_186 n729_429 n729_672

private theorem n81_24 : Solves topDown 1944 591 :=
  split n243_24 n243_105 n243_186

private theorem n243_51 : Solves topDown 5832 1239 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_132 : Solves topDown 52488 3183 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H] (by decide +kernel)

private theorem n2187_861 : Solves topDown 52488 20679 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1590 : Solves topDown 52488 38175 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_132 : Solves topDown 17496 3183 :=
  split n2187_132 n2187_861 n2187_1590

private theorem n729_375 : Solves topDown 17496 9015 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_618 : Solves topDown 157464 14847 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H] (by decide +kernel)

private theorem n6561_2805 : Solves topDown 157464 67335 :=
  leaf [.U,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4992 : Solves topDown 157464 119823 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I] (by decide +kernel)

private theorem n2187_618 : Solves topDown 52488 14847 :=
  split n6561_618 n6561_2805 n6561_4992

private theorem n6561_1347 : Solves topDown 157464 32343 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3534 : Solves topDown 157464 84831 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_5721 : Solves topDown 157464 137319 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1347 : Solves topDown 52488 32343 :=
  split n6561_1347 n6561_3534 n6561_5721

private theorem n2187_2076 : Solves topDown 52488 49839 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_618 : Solves topDown 17496 14847 :=
  split n2187_618 n2187_1347 n2187_2076

private theorem n243_132 : Solves topDown 5832 3183 :=
  split n729_132 n729_375 n729_618

private theorem n729_213 : Solves topDown 17496 5127 :=
  leaf [.U,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_456 : Solves topDown 52488 10959 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1185 : Solves topDown 157464 28455 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_3372 : Solves topDown 157464 80943 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5559 : Solves topDown 157464 133431 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1185 : Solves topDown 52488 28455 :=
  split n6561_1185 n6561_3372 n6561_5559

private theorem n2187_1914 : Solves topDown 52488 45951 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_456 : Solves topDown 17496 10959 :=
  split n2187_456 n2187_1185 n2187_1914

private theorem n729_699 : Solves topDown 17496 16791 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_213 : Solves topDown 5832 5127 :=
  split n729_213 n729_456 n729_699

private theorem n81_51 : Solves topDown 1944 1239 :=
  split n243_51 n243_132 n243_213

private theorem n729_78 : Solves topDown 17496 1887 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_321 : Solves topDown 17496 7719 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_564 : Solves topDown 52488 13551 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1293 : Solves topDown 52488 31047 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2022 : Solves topDown 52488 48543 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_564 : Solves topDown 17496 13551 :=
  split n2187_564 n2187_1293 n2187_2022

private theorem n243_78 : Solves topDown 5832 1887 :=
  split n729_78 n729_321 n729_564

private theorem n243_159 : Solves topDown 5832 3831 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_240 : Solves topDown 52488 5775 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_969 : Solves topDown 157464 23271 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3156 : Solves topDown 157464 75759 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_5343 : Solves topDown 472392 128247 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_11904 : Solves topDown 472392 285711 :=
  leaf [.U,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_18465 : Solves topDown 472392 443175 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5343 : Solves topDown 157464 128247 :=
  split n19683_5343 n19683_11904 n19683_18465

private theorem n2187_969 : Solves topDown 52488 23271 :=
  split n6561_969 n6561_3156 n6561_5343

private theorem n2187_1698 : Solves topDown 52488 40767 :=
  leaf [.U,.E,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_240 : Solves topDown 17496 5775 :=
  split n2187_240 n2187_969 n2187_1698

private theorem n6561_483 : Solves topDown 157464 11607 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_2670 : Solves topDown 157464 64095 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4857 : Solves topDown 157464 116583 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_483 : Solves topDown 52488 11607 :=
  split n6561_483 n6561_2670 n6561_4857

private theorem n6561_1212 : Solves topDown 157464 29103 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3399 : Solves topDown 157464 81591 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5586 : Solves topDown 157464 134079 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1212 : Solves topDown 52488 29103 :=
  split n6561_1212 n6561_3399 n6561_5586

private theorem n2187_1941 : Solves topDown 52488 46599 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_483 : Solves topDown 17496 11607 :=
  split n2187_483 n2187_1212 n2187_1941

private theorem n729_726 : Solves topDown 17496 17439 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_240 : Solves topDown 5832 5775 :=
  split n729_240 n729_483 n729_726

private theorem n81_78 : Solves topDown 1944 1887 :=
  split n243_78 n243_159 n243_240

private theorem n27_24 : Solves topDown 648 591 :=
  split n81_24 n81_51 n81_78

private theorem n9_6 : Solves topDown 216 159 :=
  split n27_6 n27_15 n27_24

private theorem n3_0 : Solves topDown 72 15 :=
  split n9_0 n9_3 n9_6

private theorem n6561_1 : Solves topDown 157464 39 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2188 : Solves topDown 157464 52527 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4375 : Solves topDown 157464 105015 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_1 : Solves topDown 52488 39 :=
  split n6561_1 n6561_2188 n6561_4375

private theorem n19683_730 : Solves topDown 472392 17535 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_7291 : Solves topDown 472392 174999 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_13852 : Solves topDown 472392 332463 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_730 : Solves topDown 157464 17535 :=
  split n19683_730 n19683_7291 n19683_13852

private theorem n6561_2917 : Solves topDown 157464 70023 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_5104 : Solves topDown 157464 122511 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_730 : Solves topDown 52488 17535 :=
  split n6561_730 n6561_2917 n6561_5104

private theorem n2187_1459 : Solves topDown 52488 35031 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_1 : Solves topDown 17496 39 :=
  split n2187_1 n2187_730 n2187_1459

private theorem n2187_244 : Solves topDown 52488 5871 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_973 : Solves topDown 52488 23367 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1702 : Solves topDown 157464 40863 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3889 : Solves topDown 157464 93351 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6076 : Solves topDown 157464 145839 :=
  leaf [.U,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1702 : Solves topDown 52488 40863 :=
  split n6561_1702 n6561_3889 n6561_6076

private theorem n729_244 : Solves topDown 17496 5871 :=
  split n2187_244 n2187_973 n2187_1702

private theorem n729_487 : Solves topDown 17496 11703 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_1 : Solves topDown 5832 39 :=
  split n729_1 n729_244 n729_487

private theorem n2187_82 : Solves topDown 52488 1983 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_811 : Solves topDown 52488 19479 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1540 : Solves topDown 52488 36975 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_82 : Solves topDown 17496 1983 :=
  split n2187_82 n2187_811 n2187_1540

private theorem n729_325 : Solves topDown 17496 7815 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_568 : Solves topDown 52488 13647 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1297 : Solves topDown 52488 31143 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2026 : Solves topDown 52488 48639 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_568 : Solves topDown 17496 13647 :=
  split n2187_568 n2187_1297 n2187_2026

private theorem n243_82 : Solves topDown 5832 1983 :=
  split n729_82 n729_325 n729_568

private theorem n243_163 : Solves topDown 5832 3927 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_1 : Solves topDown 1944 39 :=
  split n243_1 n243_82 n243_163

private theorem n243_28 : Solves topDown 5832 687 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_109 : Solves topDown 17496 2631 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_352 : Solves topDown 52488 8463 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1081 : Solves topDown 52488 25959 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1810 : Solves topDown 52488 43455 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_352 : Solves topDown 17496 8463 :=
  split n2187_352 n2187_1081 n2187_1810

private theorem n2187_595 : Solves topDown 52488 14295 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.I,.Z,.H,.I,.I] (by decide +kernel)

private theorem n2187_1324 : Solves topDown 52488 31791 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_2053 : Solves topDown 157464 49287 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4240 : Solves topDown 157464 101775 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_6427 : Solves topDown 472392 154263 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_12988 : Solves topDown 472392 311727 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_19549 : Solves topDown 472392 469191 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_6427 : Solves topDown 157464 154263 :=
  split n19683_6427 n19683_12988 n19683_19549

private theorem n2187_2053 : Solves topDown 52488 49287 :=
  split n6561_2053 n6561_4240 n6561_6427

private theorem n729_595 : Solves topDown 17496 14295 :=
  split n2187_595 n2187_1324 n2187_2053

private theorem n243_109 : Solves topDown 5832 2631 :=
  split n729_109 n729_352 n729_595

private theorem n729_190 : Solves topDown 17496 4575 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n729_433 : Solves topDown 17496 10407 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_676 : Solves topDown 17496 16239 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_190 : Solves topDown 5832 4575 :=
  split n729_190 n729_433 n729_676

private theorem n81_28 : Solves topDown 1944 687 :=
  split n243_28 n243_109 n243_190

private theorem n2187_55 : Solves topDown 52488 1335 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_784 : Solves topDown 52488 18831 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1513 : Solves topDown 52488 36327 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_55 : Solves topDown 17496 1335 :=
  split n2187_55 n2187_784 n2187_1513

private theorem n729_298 : Solves topDown 17496 7167 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_541 : Solves topDown 17496 12999 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_55 : Solves topDown 5832 1335 :=
  split n729_55 n729_298 n729_541

private theorem n729_136 : Solves topDown 17496 3279 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_379 : Solves topDown 157464 9111 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n6561_2566 : Solves topDown 157464 61599 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_4753 : Solves topDown 157464 114087 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_379 : Solves topDown 52488 9111 :=
  split n6561_379 n6561_2566 n6561_4753

private theorem n2187_1108 : Solves topDown 52488 26607 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1837 : Solves topDown 52488 44103 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_379 : Solves topDown 17496 9111 :=
  split n2187_379 n2187_1108 n2187_1837

private theorem n6561_622 : Solves topDown 157464 14943 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2809 : Solves topDown 157464 67431 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4996 : Solves topDown 157464 119919 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_622 : Solves topDown 52488 14943 :=
  split n6561_622 n6561_2809 n6561_4996

private theorem n6561_1351 : Solves topDown 157464 32439 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3538 : Solves topDown 157464 84927 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5725 : Solves topDown 157464 137415 :=
  leaf [.U,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1351 : Solves topDown 52488 32439 :=
  split n6561_1351 n6561_3538 n6561_5725

private theorem n2187_2080 : Solves topDown 52488 49935 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_622 : Solves topDown 17496 14943 :=
  split n2187_622 n2187_1351 n2187_2080

private theorem n243_136 : Solves topDown 5832 3279 :=
  split n729_136 n729_379 n729_622

private theorem n729_217 : Solves topDown 17496 5223 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_460 : Solves topDown 52488 11055 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.I,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_1189 : Solves topDown 52488 28551 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_1918 : Solves topDown 52488 46047 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_460 : Solves topDown 17496 11055 :=
  split n2187_460 n2187_1189 n2187_1918

private theorem n729_703 : Solves topDown 17496 16887 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_217 : Solves topDown 5832 5223 :=
  split n729_217 n729_460 n729_703

private theorem n81_55 : Solves topDown 1944 1335 :=
  split n243_55 n243_136 n243_217

private theorem n27_1 : Solves topDown 648 39 :=
  split n81_1 n81_28 n81_55

private theorem n2187_10 : Solves topDown 52488 255 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_739 : Solves topDown 52488 17751 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n2187_1468 : Solves topDown 52488 35247 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_10 : Solves topDown 17496 255 :=
  split n2187_10 n2187_739 n2187_1468

private theorem n2187_253 : Solves topDown 52488 6087 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_982 : Solves topDown 52488 23583 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1711 : Solves topDown 52488 41079 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_253 : Solves topDown 17496 6087 :=
  split n2187_253 n2187_982 n2187_1711

private theorem n729_496 : Solves topDown 17496 11919 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_10 : Solves topDown 5832 255 :=
  split n729_10 n729_253 n729_496

private theorem n2187_91 : Solves topDown 52488 2199 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_820 : Solves topDown 52488 19695 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n6561_1549 : Solves topDown 157464 37191 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3736 : Solves topDown 157464 89679 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5923 : Solves topDown 157464 142167 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1549 : Solves topDown 52488 37191 :=
  split n6561_1549 n6561_3736 n6561_5923

private theorem n729_91 : Solves topDown 17496 2199 :=
  split n2187_91 n2187_820 n2187_1549

private theorem n2187_334 : Solves topDown 52488 8031 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1063 : Solves topDown 157464 25527 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3250 : Solves topDown 157464 78015 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5437 : Solves topDown 157464 130503 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1063 : Solves topDown 52488 25527 :=
  split n6561_1063 n6561_3250 n6561_5437

private theorem n2187_1792 : Solves topDown 52488 43023 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_334 : Solves topDown 17496 8031 :=
  split n2187_334 n2187_1063 n2187_1792

private theorem n6561_577 : Solves topDown 157464 13863 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2764 : Solves topDown 157464 66351 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_4951 : Solves topDown 472392 118839 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n19683_11512 : Solves topDown 472392 276303 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n19683_18073 : Solves topDown 472392 433767 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_4951 : Solves topDown 157464 118839 :=
  split n19683_4951 n19683_11512 n19683_18073

private theorem n2187_577 : Solves topDown 52488 13863 :=
  split n6561_577 n6561_2764 n6561_4951

private theorem n6561_1306 : Solves topDown 157464 31359 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n6561_3493 : Solves topDown 157464 83847 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5680 : Solves topDown 157464 136335 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1306 : Solves topDown 52488 31359 :=
  split n6561_1306 n6561_3493 n6561_5680

private theorem n2187_2035 : Solves topDown 52488 48855 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_577 : Solves topDown 17496 13863 :=
  split n2187_577 n2187_1306 n2187_2035

private theorem n243_91 : Solves topDown 5832 2199 :=
  split n729_91 n729_334 n729_577

private theorem n243_172 : Solves topDown 5832 4143 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n81_10 : Solves topDown 1944 255 :=
  split n243_10 n243_91 n243_172

private theorem n729_37 : Solves topDown 17496 903 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.I] (by decide +kernel)

private theorem n2187_280 : Solves topDown 52488 6735 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1009 : Solves topDown 52488 24231 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_1738 : Solves topDown 157464 41727 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3925 : Solves topDown 157464 94215 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6112 : Solves topDown 157464 146703 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1738 : Solves topDown 52488 41727 :=
  split n6561_1738 n6561_3925 n6561_6112

private theorem n729_280 : Solves topDown 17496 6735 :=
  split n2187_280 n2187_1009 n2187_1738

private theorem n2187_523 : Solves topDown 52488 12567 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1252 : Solves topDown 52488 30063 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1981 : Solves topDown 52488 47559 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_523 : Solves topDown 17496 12567 :=
  split n2187_523 n2187_1252 n2187_1981

private theorem n243_37 : Solves topDown 5832 903 :=
  split n729_37 n729_280 n729_523

private theorem n729_118 : Solves topDown 17496 2847 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.Z,.H,.I] (by decide +kernel)

private theorem n729_361 : Solves topDown 17496 8679 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_604 : Solves topDown 52488 14511 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1333 : Solves topDown 52488 32007 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.I] (by decide +kernel)

private theorem n6561_2062 : Solves topDown 157464 49503 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.I] (by decide +kernel)

private theorem n6561_4249 : Solves topDown 157464 101991 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_6436 : Solves topDown 157464 154479 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_2062 : Solves topDown 52488 49503 :=
  split n6561_2062 n6561_4249 n6561_6436

private theorem n729_604 : Solves topDown 17496 14511 :=
  split n2187_604 n2187_1333 n2187_2062

private theorem n243_118 : Solves topDown 5832 2847 :=
  split n729_118 n729_361 n729_604

private theorem n729_199 : Solves topDown 17496 4791 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I] (by decide +kernel)

private theorem n729_442 : Solves topDown 17496 10623 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_685 : Solves topDown 17496 16455 :=
  leaf [.U,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_199 : Solves topDown 5832 4791 :=
  split n729_199 n729_442 n729_685

private theorem n81_37 : Solves topDown 1944 903 :=
  split n243_37 n243_118 n243_199

private theorem n243_64 : Solves topDown 5832 1551 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_145 : Solves topDown 52488 3495 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_874 : Solves topDown 52488 20991 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1603 : Solves topDown 52488 38487 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_145 : Solves topDown 17496 3495 :=
  split n2187_145 n2187_874 n2187_1603

private theorem n2187_388 : Solves topDown 52488 9327 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1117 : Solves topDown 52488 26823 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1846 : Solves topDown 157464 44319 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_4033 : Solves topDown 157464 96807 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6220 : Solves topDown 157464 149295 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1846 : Solves topDown 52488 44319 :=
  split n6561_1846 n6561_4033 n6561_6220

private theorem n729_388 : Solves topDown 17496 9327 :=
  split n2187_388 n2187_1117 n2187_1846

private theorem n729_631 : Solves topDown 17496 15159 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_145 : Solves topDown 5832 3495 :=
  split n729_145 n729_388 n729_631

private theorem n2187_226 : Solves topDown 52488 5439 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_955 : Solves topDown 52488 22935 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1684 : Solves topDown 52488 40431 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_226 : Solves topDown 17496 5439 :=
  split n2187_226 n2187_955 n2187_1684

private theorem n2187_469 : Solves topDown 52488 11271 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1198 : Solves topDown 52488 28767 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1927 : Solves topDown 52488 46263 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_469 : Solves topDown 17496 11271 :=
  split n2187_469 n2187_1198 n2187_1927

private theorem n2187_712 : Solves topDown 52488 17103 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1441 : Solves topDown 157464 34599 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3628 : Solves topDown 157464 87087 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5815 : Solves topDown 157464 139575 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1441 : Solves topDown 52488 34599 :=
  split n6561_1441 n6561_3628 n6561_5815

private theorem n2187_2170 : Solves topDown 52488 52095 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_712 : Solves topDown 17496 17103 :=
  split n2187_712 n2187_1441 n2187_2170

private theorem n243_226 : Solves topDown 5832 5439 :=
  split n729_226 n729_469 n729_712

private theorem n81_64 : Solves topDown 1944 1551 :=
  split n243_64 n243_145 n243_226

private theorem n27_10 : Solves topDown 648 255 :=
  split n81_10 n81_37 n81_64

private theorem n729_19 : Solves topDown 17496 471 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_262 : Solves topDown 157464 6303 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_2449 : Solves topDown 157464 58791 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4636 : Solves topDown 157464 111279 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_262 : Solves topDown 52488 6303 :=
  split n6561_262 n6561_2449 n6561_4636

private theorem n2187_991 : Solves topDown 52488 23799 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1720 : Solves topDown 52488 41295 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_262 : Solves topDown 17496 6303 :=
  split n2187_262 n2187_991 n2187_1720

private theorem n2187_505 : Solves topDown 52488 12135 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1234 : Solves topDown 52488 29631 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1963 : Solves topDown 52488 47127 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_505 : Solves topDown 17496 12135 :=
  split n2187_505 n2187_1234 n2187_1963

private theorem n243_19 : Solves topDown 5832 471 :=
  split n729_19 n729_262 n729_505

private theorem n729_100 : Solves topDown 17496 2415 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_343 : Solves topDown 52488 8247 :=
  leaf [.U,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1072 : Solves topDown 52488 25743 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.U,.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_1801 : Solves topDown 472392 43239 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_8362 : Solves topDown 472392 200703 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_14923 : Solves topDown 472392 358167 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.Z,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1801 : Solves topDown 157464 43239 :=
  split n19683_1801 n19683_8362 n19683_14923

private theorem n6561_3988 : Solves topDown 157464 95727 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_6175 : Solves topDown 157464 148215 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1801 : Solves topDown 52488 43239 :=
  split n6561_1801 n6561_3988 n6561_6175

private theorem n729_343 : Solves topDown 17496 8247 :=
  split n2187_343 n2187_1072 n2187_1801

private theorem n2187_586 : Solves topDown 52488 14079 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1315 : Solves topDown 157464 31575 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.U,.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3502 : Solves topDown 157464 84063 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_5689 : Solves topDown 157464 136551 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1315 : Solves topDown 52488 31575 :=
  split n6561_1315 n6561_3502 n6561_5689

private theorem n2187_2044 : Solves topDown 52488 49071 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_586 : Solves topDown 17496 14079 :=
  split n2187_586 n2187_1315 n2187_2044

private theorem n243_100 : Solves topDown 5832 2415 :=
  split n729_100 n729_343 n729_586

private theorem n243_181 : Solves topDown 5832 4359 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_19 : Solves topDown 1944 471 :=
  split n243_19 n243_100 n243_181

private theorem n2187_46 : Solves topDown 52488 1119 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_775 : Solves topDown 52488 18615 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H] (by decide +kernel)

private theorem n2187_1504 : Solves topDown 52488 36111 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_46 : Solves topDown 17496 1119 :=
  split n2187_46 n2187_775 n2187_1504

private theorem n2187_289 : Solves topDown 52488 6951 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1018 : Solves topDown 52488 24447 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n2187_1747 : Solves topDown 52488 41943 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_289 : Solves topDown 17496 6951 :=
  split n2187_289 n2187_1018 n2187_1747

private theorem n6561_532 : Solves topDown 157464 12783 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_2719 : Solves topDown 157464 65271 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4906 : Solves topDown 157464 117759 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_532 : Solves topDown 52488 12783 :=
  split n6561_532 n6561_2719 n6561_4906

private theorem n2187_1261 : Solves topDown 52488 30279 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1990 : Solves topDown 52488 47775 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_532 : Solves topDown 17496 12783 :=
  split n2187_532 n2187_1261 n2187_1990

private theorem n243_46 : Solves topDown 5832 1119 :=
  split n729_46 n729_289 n729_532

private theorem n243_127 : Solves topDown 5832 3063 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_208 : Solves topDown 52488 5007 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_937 : Solves topDown 52488 22503 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1666 : Solves topDown 52488 39999 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.I,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_208 : Solves topDown 17496 5007 :=
  split n2187_208 n2187_937 n2187_1666

private theorem n729_451 : Solves topDown 17496 10839 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_694 : Solves topDown 52488 16671 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1423 : Solves topDown 52488 34167 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2152 : Solves topDown 52488 51663 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_694 : Solves topDown 17496 16671 :=
  split n2187_694 n2187_1423 n2187_2152

private theorem n243_208 : Solves topDown 5832 5007 :=
  split n729_208 n729_451 n729_694

private theorem n81_46 : Solves topDown 1944 1119 :=
  split n243_46 n243_127 n243_208

private theorem n729_73 : Solves topDown 17496 1767 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_316 : Solves topDown 17496 7599 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_559 : Solves topDown 17496 13431 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_73 : Solves topDown 5832 1767 :=
  split n729_73 n729_316 n729_559

private theorem n2187_154 : Solves topDown 52488 3711 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_883 : Solves topDown 52488 21207 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1612 : Solves topDown 52488 38703 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_154 : Solves topDown 17496 3711 :=
  split n2187_154 n2187_883 n2187_1612

private theorem n729_397 : Solves topDown 17496 9543 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_640 : Solves topDown 52488 15375 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1369 : Solves topDown 52488 32871 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2098 : Solves topDown 52488 50367 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_640 : Solves topDown 17496 15375 :=
  split n2187_640 n2187_1369 n2187_2098

private theorem n243_154 : Solves topDown 5832 3711 :=
  split n729_154 n729_397 n729_640

private theorem n6561_235 : Solves topDown 157464 5655 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_2422 : Solves topDown 157464 58143 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4609 : Solves topDown 157464 110631 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_235 : Solves topDown 52488 5655 :=
  split n6561_235 n6561_2422 n6561_4609

private theorem n2187_964 : Solves topDown 52488 23151 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I,.U,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1693 : Solves topDown 157464 40647 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3880 : Solves topDown 157464 93135 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_6067 : Solves topDown 157464 145623 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1693 : Solves topDown 52488 40647 :=
  split n6561_1693 n6561_3880 n6561_6067

private theorem n729_235 : Solves topDown 17496 5655 :=
  split n2187_235 n2187_964 n2187_1693

private theorem n6561_478 : Solves topDown 157464 11487 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2665 : Solves topDown 157464 63975 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4852 : Solves topDown 157464 116463 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_478 : Solves topDown 52488 11487 :=
  split n6561_478 n6561_2665 n6561_4852

private theorem n2187_1207 : Solves topDown 52488 28983 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1936 : Solves topDown 52488 46479 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_478 : Solves topDown 17496 11487 :=
  split n2187_478 n2187_1207 n2187_1936

private theorem n2187_721 : Solves topDown 52488 17319 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1450 : Solves topDown 52488 34815 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2179 : Solves topDown 52488 52311 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_721 : Solves topDown 17496 17319 :=
  split n2187_721 n2187_1450 n2187_2179

private theorem n243_235 : Solves topDown 5832 5655 :=
  split n729_235 n729_478 n729_721

private theorem n81_73 : Solves topDown 1944 1767 :=
  split n243_73 n243_154 n243_235

private theorem n27_19 : Solves topDown 648 471 :=
  split n81_19 n81_46 n81_73

private theorem n9_1 : Solves topDown 216 39 :=
  split n27_1 n27_10 n27_19

private theorem n729_4 : Solves topDown 17496 111 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n2187_247 : Solves topDown 52488 5943 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_976 : Solves topDown 52488 23439 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1705 : Solves topDown 52488 40935 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_247 : Solves topDown 17496 5943 :=
  split n2187_247 n2187_976 n2187_1705

private theorem n2187_490 : Solves topDown 52488 11775 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1219 : Solves topDown 52488 29271 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1948 : Solves topDown 52488 46767 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_490 : Solves topDown 17496 11775 :=
  split n2187_490 n2187_1219 n2187_1948

private theorem n243_4 : Solves topDown 5832 111 :=
  split n729_4 n729_247 n729_490

private theorem n2187_85 : Solves topDown 52488 2055 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.I,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_814 : Solves topDown 52488 19551 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1543 : Solves topDown 157464 37047 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n19683_3730 : Solves topDown 472392 89535 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n19683_10291 : Solves topDown 472392 246999 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n59049_16852 : Solves topDown 1417176 404463 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n59049_36535 : Solves topDown 1417176 876855 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n59049_56218 : Solves topDown 1417176 1349247 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n19683_16852 : Solves topDown 472392 404463 :=
  split n59049_16852 n59049_36535 n59049_56218

private theorem n6561_3730 : Solves topDown 157464 89535 :=
  split n19683_3730 n19683_10291 n19683_16852

private theorem n6561_5917 : Solves topDown 157464 142023 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1543 : Solves topDown 52488 37047 :=
  split n6561_1543 n6561_3730 n6561_5917

private theorem n729_85 : Solves topDown 17496 2055 :=
  split n2187_85 n2187_814 n2187_1543

private theorem n6561_328 : Solves topDown 157464 7887 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_2515 : Solves topDown 157464 60375 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H] (by decide +kernel)

private theorem n6561_4702 : Solves topDown 157464 112863 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.I,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_328 : Solves topDown 52488 7887 :=
  split n6561_328 n6561_2515 n6561_4702

private theorem n6561_1057 : Solves topDown 157464 25383 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_3244 : Solves topDown 157464 77871 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_5431 : Solves topDown 157464 130359 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1057 : Solves topDown 52488 25383 :=
  split n6561_1057 n6561_3244 n6561_5431

private theorem n6561_1786 : Solves topDown 157464 42879 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_3973 : Solves topDown 157464 95367 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6160 : Solves topDown 157464 147855 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1786 : Solves topDown 52488 42879 :=
  split n6561_1786 n6561_3973 n6561_6160

private theorem n729_328 : Solves topDown 17496 7887 :=
  split n2187_328 n2187_1057 n2187_1786

private theorem n2187_571 : Solves topDown 52488 13719 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1300 : Solves topDown 52488 31215 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2029 : Solves topDown 52488 48711 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n729_571 : Solves topDown 17496 13719 :=
  split n2187_571 n2187_1300 n2187_2029

private theorem n243_85 : Solves topDown 5832 2055 :=
  split n729_85 n729_328 n729_571

private theorem n6561_166 : Solves topDown 157464 3999 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2353 : Solves topDown 157464 56487 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n6561_4540 : Solves topDown 157464 108975 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_166 : Solves topDown 52488 3999 :=
  split n6561_166 n6561_2353 n6561_4540

private theorem n2187_895 : Solves topDown 52488 21495 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1624 : Solves topDown 52488 38991 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_166 : Solves topDown 17496 3999 :=
  split n2187_166 n2187_895 n2187_1624

private theorem n729_409 : Solves topDown 17496 9831 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_652 : Solves topDown 157464 15663 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_2839 : Solves topDown 157464 68151 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_5026 : Solves topDown 157464 120639 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_652 : Solves topDown 52488 15663 :=
  split n6561_652 n6561_2839 n6561_5026

private theorem n2187_1381 : Solves topDown 52488 33159 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2110 : Solves topDown 157464 50655 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.Z,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n19683_4297 : Solves topDown 472392 103143 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n19683_10858 : Solves topDown 472392 260607 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n19683_17419 : Solves topDown 472392 418071 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_4297 : Solves topDown 157464 103143 :=
  split n19683_4297 n19683_10858 n19683_17419

private theorem n6561_6484 : Solves topDown 157464 155631 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2110 : Solves topDown 52488 50655 :=
  split n6561_2110 n6561_4297 n6561_6484

private theorem n729_652 : Solves topDown 17496 15663 :=
  split n2187_652 n2187_1381 n2187_2110

private theorem n243_166 : Solves topDown 5832 3999 :=
  split n729_166 n729_409 n729_652

private theorem n81_4 : Solves topDown 1944 111 :=
  split n243_4 n243_85 n243_166

private theorem n6561_31 : Solves topDown 157464 759 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_2218 : Solves topDown 472392 53247 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_8779 : Solves topDown 472392 210711 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n19683_15340 : Solves topDown 472392 368175 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_2218 : Solves topDown 157464 53247 :=
  split n19683_2218 n19683_8779 n19683_15340

private theorem n6561_4405 : Solves topDown 157464 105735 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.U,.O,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n2187_31 : Solves topDown 52488 759 :=
  split n6561_31 n6561_2218 n6561_4405

private theorem n6561_760 : Solves topDown 157464 18255 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n19683_2947 : Solves topDown 472392 70743 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_9508 : Solves topDown 472392 228207 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n19683_16069 : Solves topDown 472392 385671 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_2947 : Solves topDown 157464 70743 :=
  split n19683_2947 n19683_9508 n19683_16069

private theorem n6561_5134 : Solves topDown 157464 123231 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_760 : Solves topDown 52488 18255 :=
  split n6561_760 n6561_2947 n6561_5134

private theorem n6561_1489 : Solves topDown 157464 35751 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3676 : Solves topDown 157464 88239 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5863 : Solves topDown 157464 140727 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1489 : Solves topDown 52488 35751 :=
  split n6561_1489 n6561_3676 n6561_5863

private theorem n729_31 : Solves topDown 17496 759 :=
  split n2187_31 n2187_760 n2187_1489

private theorem n729_274 : Solves topDown 17496 6591 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.I,.I,.E,.I,.I] (by decide +kernel)

private theorem n6561_517 : Solves topDown 157464 12423 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n19683_2704 : Solves topDown 472392 64911 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n19683_9265 : Solves topDown 472392 222375 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_15826 : Solves topDown 472392 379839 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_2704 : Solves topDown 157464 64911 :=
  split n19683_2704 n19683_9265 n19683_15826

private theorem n6561_4891 : Solves topDown 157464 117399 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_517 : Solves topDown 52488 12423 :=
  split n6561_517 n6561_2704 n6561_4891

private theorem n2187_1246 : Solves topDown 52488 29919 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1975 : Solves topDown 52488 47415 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_517 : Solves topDown 17496 12423 :=
  split n2187_517 n2187_1246 n2187_1975

private theorem n243_31 : Solves topDown 5832 759 :=
  split n729_31 n729_274 n729_517

private theorem n729_112 : Solves topDown 17496 2703 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_355 : Solves topDown 17496 8535 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.I] (by decide +kernel)

private theorem n729_598 : Solves topDown 17496 14367 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.U,.O,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n243_112 : Solves topDown 5832 2703 :=
  split n729_112 n729_355 n729_598

private theorem n243_193 : Solves topDown 5832 4647 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n81_31 : Solves topDown 1944 759 :=
  split n243_31 n243_112 n243_193

private theorem n243_58 : Solves topDown 5832 1407 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.Z,.H,.I,.I] (by decide +kernel)

private theorem n2187_139 : Solves topDown 52488 3351 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_868 : Solves topDown 52488 20847 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1597 : Solves topDown 52488 38343 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_139 : Solves topDown 17496 3351 :=
  split n2187_139 n2187_868 n2187_1597

private theorem n2187_382 : Solves topDown 52488 9183 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1111 : Solves topDown 52488 26679 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1840 : Solves topDown 52488 44175 :=
  leaf [.U,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_382 : Solves topDown 17496 9183 :=
  split n2187_382 n2187_1111 n2187_1840

private theorem n2187_625 : Solves topDown 52488 15015 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1354 : Solves topDown 157464 32511 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_3541 : Solves topDown 157464 84999 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5728 : Solves topDown 157464 137487 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1354 : Solves topDown 52488 32511 :=
  split n6561_1354 n6561_3541 n6561_5728

private theorem n2187_2083 : Solves topDown 52488 50007 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_625 : Solves topDown 17496 15015 :=
  split n2187_625 n2187_1354 n2187_2083

private theorem n243_139 : Solves topDown 5832 3351 :=
  split n729_139 n729_382 n729_625

private theorem n6561_220 : Solves topDown 157464 5295 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_2407 : Solves topDown 157464 57783 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4594 : Solves topDown 157464 110271 :=
  leaf [.U,.E,.E,.E,.I,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_220 : Solves topDown 52488 5295 :=
  split n6561_220 n6561_2407 n6561_4594

private theorem n2187_949 : Solves topDown 52488 22791 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1678 : Solves topDown 52488 40287 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_220 : Solves topDown 17496 5295 :=
  split n2187_220 n2187_949 n2187_1678

private theorem n2187_463 : Solves topDown 52488 11127 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1192 : Solves topDown 52488 28623 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1921 : Solves topDown 52488 46119 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_463 : Solves topDown 17496 11127 :=
  split n2187_463 n2187_1192 n2187_1921

private theorem n729_706 : Solves topDown 17496 16959 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n243_220 : Solves topDown 5832 5295 :=
  split n729_220 n729_463 n729_706

private theorem n81_58 : Solves topDown 1944 1407 :=
  split n243_58 n243_139 n243_220

private theorem n27_4 : Solves topDown 648 111 :=
  split n81_4 n81_31 n81_58

private theorem n243_13 : Solves topDown 5832 327 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_94 : Solves topDown 5832 2271 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_175 : Solves topDown 17496 4215 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_418 : Solves topDown 157464 10047 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2605 : Solves topDown 157464 62535 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_4792 : Solves topDown 157464 115023 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_418 : Solves topDown 52488 10047 :=
  split n6561_418 n6561_2605 n6561_4792

private theorem n2187_1147 : Solves topDown 52488 27543 :=
  leaf [.U,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1876 : Solves topDown 52488 45039 :=
  leaf [.U,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_418 : Solves topDown 17496 10047 :=
  split n2187_418 n2187_1147 n2187_1876

private theorem n2187_661 : Solves topDown 52488 15879 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_1390 : Solves topDown 157464 33375 :=
  leaf [.U,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3577 : Solves topDown 157464 85863 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_5764 : Solves topDown 157464 138351 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1390 : Solves topDown 52488 33375 :=
  split n6561_1390 n6561_3577 n6561_5764

private theorem n2187_2119 : Solves topDown 52488 50871 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.I,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_661 : Solves topDown 17496 15879 :=
  split n2187_661 n2187_1390 n2187_2119

private theorem n243_175 : Solves topDown 5832 4215 :=
  split n729_175 n729_418 n729_661

private theorem n81_13 : Solves topDown 1944 327 :=
  split n243_13 n243_94 n243_175

private theorem n2187_40 : Solves topDown 52488 975 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_769 : Solves topDown 52488 18471 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1498 : Solves topDown 52488 35967 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_40 : Solves topDown 17496 975 :=
  split n2187_40 n2187_769 n2187_1498

private theorem n729_283 : Solves topDown 17496 6807 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_526 : Solves topDown 52488 12639 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1255 : Solves topDown 52488 30135 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1984 : Solves topDown 52488 47631 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_526 : Solves topDown 17496 12639 :=
  split n2187_526 n2187_1255 n2187_1984

private theorem n243_40 : Solves topDown 5832 975 :=
  split n729_40 n729_283 n729_526

private theorem n729_121 : Solves topDown 17496 2919 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_364 : Solves topDown 52488 8751 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_1093 : Solves topDown 157464 26247 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_3280 : Solves topDown 157464 78735 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5467 : Solves topDown 157464 131223 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1093 : Solves topDown 52488 26247 :=
  split n6561_1093 n6561_3280 n6561_5467

private theorem n6561_1822 : Solves topDown 157464 43743 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4009 : Solves topDown 157464 96231 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6196 : Solves topDown 157464 148719 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1822 : Solves topDown 52488 43743 :=
  split n6561_1822 n6561_4009 n6561_6196

private theorem n729_364 : Solves topDown 17496 8751 :=
  split n2187_364 n2187_1093 n2187_1822

private theorem n6561_607 : Solves topDown 157464 14583 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2794 : Solves topDown 157464 67071 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_4981 : Solves topDown 472392 119559 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n19683_11542 : Solves topDown 472392 277023 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n19683_18103 : Solves topDown 472392 434487 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_4981 : Solves topDown 157464 119559 :=
  split n19683_4981 n19683_11542 n19683_18103

private theorem n2187_607 : Solves topDown 52488 14583 :=
  split n6561_607 n6561_2794 n6561_4981

private theorem n2187_1336 : Solves topDown 52488 32079 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2065 : Solves topDown 52488 49575 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_607 : Solves topDown 17496 14583 :=
  split n2187_607 n2187_1336 n2187_2065

private theorem n243_121 : Solves topDown 5832 2919 :=
  split n729_121 n729_364 n729_607

private theorem n6561_202 : Solves topDown 157464 4863 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_2389 : Solves topDown 472392 57351 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I] (by decide +kernel)

private theorem n19683_8950 : Solves topDown 472392 214815 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I] (by decide +kernel)

private theorem n19683_15511 : Solves topDown 472392 372279 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_2389 : Solves topDown 157464 57351 :=
  split n19683_2389 n19683_8950 n19683_15511

private theorem n6561_4576 : Solves topDown 157464 109839 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_202 : Solves topDown 52488 4863 :=
  split n6561_202 n6561_2389 n6561_4576

private theorem n6561_931 : Solves topDown 157464 22359 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3118 : Solves topDown 157464 74847 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5305 : Solves topDown 157464 127335 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_931 : Solves topDown 52488 22359 :=
  split n6561_931 n6561_3118 n6561_5305

private theorem n2187_1660 : Solves topDown 52488 39855 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_202 : Solves topDown 17496 4863 :=
  split n2187_202 n2187_931 n2187_1660

private theorem n6561_445 : Solves topDown 157464 10695 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2632 : Solves topDown 157464 63183 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n6561_4819 : Solves topDown 157464 115671 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_445 : Solves topDown 52488 10695 :=
  split n6561_445 n6561_2632 n6561_4819

private theorem n2187_1174 : Solves topDown 52488 28191 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.O,.O,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1903 : Solves topDown 52488 45687 :=
  leaf [.U,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n729_445 : Solves topDown 17496 10695 :=
  split n2187_445 n2187_1174 n2187_1903

private theorem n729_688 : Solves topDown 17496 16527 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_202 : Solves topDown 5832 4863 :=
  split n729_202 n729_445 n729_688

private theorem n81_40 : Solves topDown 1944 975 :=
  split n243_40 n243_121 n243_202

private theorem n729_67 : Solves topDown 17496 1623 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_310 : Solves topDown 52488 7455 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1039 : Solves topDown 52488 24951 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1768 : Solves topDown 52488 42447 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_310 : Solves topDown 17496 7455 :=
  split n2187_310 n2187_1039 n2187_1768

private theorem n2187_553 : Solves topDown 52488 13287 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1282 : Solves topDown 52488 30783 :=
  leaf [.U,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2011 : Solves topDown 52488 48279 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H] (by decide +kernel)

private theorem n729_553 : Solves topDown 17496 13287 :=
  split n2187_553 n2187_1282 n2187_2011

private theorem n243_67 : Solves topDown 5832 1623 :=
  split n729_67 n729_310 n729_553

private theorem n729_148 : Solves topDown 17496 3567 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_391 : Solves topDown 17496 9399 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_634 : Solves topDown 17496 15231 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_148 : Solves topDown 5832 3567 :=
  split n729_148 n729_391 n729_634

private theorem n6561_229 : Solves topDown 157464 5511 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_2416 : Solves topDown 157464 57999 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.I,.E,.I,.I,.I,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4603 : Solves topDown 157464 110487 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_229 : Solves topDown 52488 5511 :=
  split n6561_229 n6561_2416 n6561_4603

private theorem n2187_958 : Solves topDown 52488 23007 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1687 : Solves topDown 52488 40503 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_229 : Solves topDown 17496 5511 :=
  split n2187_229 n2187_958 n2187_1687

private theorem n2187_472 : Solves topDown 52488 11343 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1201 : Solves topDown 52488 28839 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1930 : Solves topDown 157464 46335 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4117 : Solves topDown 157464 98823 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_6304 : Solves topDown 157464 151311 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1930 : Solves topDown 52488 46335 :=
  split n6561_1930 n6561_4117 n6561_6304

private theorem n729_472 : Solves topDown 17496 11343 :=
  split n2187_472 n2187_1201 n2187_1930

private theorem n729_715 : Solves topDown 17496 17175 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_229 : Solves topDown 5832 5511 :=
  split n729_229 n729_472 n729_715

private theorem n81_67 : Solves topDown 1944 1623 :=
  split n243_67 n243_148 n243_229

private theorem n27_13 : Solves topDown 648 327 :=
  split n81_13 n81_40 n81_67

private theorem n81_22 : Solves topDown 1944 543 :=
  leaf [.O,.E,.E,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n243_49 : Solves topDown 5832 1191 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_130 : Solves topDown 52488 3135 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H] (by decide +kernel)

private theorem n2187_859 : Solves topDown 52488 20631 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1588 : Solves topDown 52488 38127 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_130 : Solves topDown 17496 3135 :=
  split n2187_130 n2187_859 n2187_1588

private theorem n729_373 : Solves topDown 17496 8967 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_616 : Solves topDown 52488 14799 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1345 : Solves topDown 52488 32295 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2074 : Solves topDown 52488 49791 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_616 : Solves topDown 17496 14799 :=
  split n2187_616 n2187_1345 n2187_2074

private theorem n243_130 : Solves topDown 5832 3135 :=
  split n729_130 n729_373 n729_616

private theorem n243_211 : Solves topDown 5832 5079 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_49 : Solves topDown 1944 1191 :=
  split n243_49 n243_130 n243_211

private theorem n2187_76 : Solves topDown 52488 1839 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_805 : Solves topDown 52488 19335 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1534 : Solves topDown 52488 36831 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_76 : Solves topDown 17496 1839 :=
  split n2187_76 n2187_805 n2187_1534

private theorem n6561_319 : Solves topDown 157464 7671 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n6561_2506 : Solves topDown 157464 60159 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.I,.I] (by decide +kernel)

private theorem n6561_4693 : Solves topDown 157464 112647 :=
  leaf [.U,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_319 : Solves topDown 52488 7671 :=
  split n6561_319 n6561_2506 n6561_4693

private theorem n6561_1048 : Solves topDown 157464 25167 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_3235 : Solves topDown 157464 77655 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n6561_5422 : Solves topDown 157464 130143 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1048 : Solves topDown 52488 25167 :=
  split n6561_1048 n6561_3235 n6561_5422

private theorem n2187_1777 : Solves topDown 52488 42663 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_319 : Solves topDown 17496 7671 :=
  split n2187_319 n2187_1048 n2187_1777

private theorem n2187_562 : Solves topDown 52488 13503 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_1291 : Solves topDown 157464 30999 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3478 : Solves topDown 157464 83487 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_5665 : Solves topDown 157464 135975 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1291 : Solves topDown 52488 30999 :=
  split n6561_1291 n6561_3478 n6561_5665

private theorem n2187_2020 : Solves topDown 52488 48495 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_562 : Solves topDown 17496 13503 :=
  split n2187_562 n2187_1291 n2187_2020

private theorem n243_76 : Solves topDown 5832 1839 :=
  split n729_76 n729_319 n729_562

private theorem n729_157 : Solves topDown 17496 3783 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_400 : Solves topDown 52488 9615 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1129 : Solves topDown 52488 27111 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1858 : Solves topDown 157464 44607 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_4045 : Solves topDown 157464 97095 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_6232 : Solves topDown 472392 149583 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_12793 : Solves topDown 472392 307047 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_19354 : Solves topDown 472392 464511 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_6232 : Solves topDown 157464 149583 :=
  split n19683_6232 n19683_12793 n19683_19354

private theorem n2187_1858 : Solves topDown 52488 44607 :=
  split n6561_1858 n6561_4045 n6561_6232

private theorem n729_400 : Solves topDown 17496 9615 :=
  split n2187_400 n2187_1129 n2187_1858

private theorem n729_643 : Solves topDown 17496 15447 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_157 : Solves topDown 5832 3783 :=
  split n729_157 n729_400 n729_643

private theorem n729_238 : Solves topDown 17496 5727 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_481 : Solves topDown 17496 11559 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_724 : Solves topDown 17496 17391 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_238 : Solves topDown 5832 5727 :=
  split n729_238 n729_481 n729_724

private theorem n81_76 : Solves topDown 1944 1839 :=
  split n243_76 n243_157 n243_238

private theorem n27_22 : Solves topDown 648 543 :=
  split n81_22 n81_49 n81_76

private theorem n9_4 : Solves topDown 216 111 :=
  split n27_4 n27_13 n27_22

private theorem n729_7 : Solves topDown 17496 183 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_250 : Solves topDown 52488 6015 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_979 : Solves topDown 52488 23511 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_1708 : Solves topDown 157464 41007 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3895 : Solves topDown 157464 93495 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_6082 : Solves topDown 157464 145983 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1708 : Solves topDown 52488 41007 :=
  split n6561_1708 n6561_3895 n6561_6082

private theorem n729_250 : Solves topDown 17496 6015 :=
  split n2187_250 n2187_979 n2187_1708

private theorem n729_493 : Solves topDown 17496 11847 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_7 : Solves topDown 5832 183 :=
  split n729_7 n729_250 n729_493

private theorem n6561_88 : Solves topDown 157464 2127 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2275 : Solves topDown 157464 54615 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_4462 : Solves topDown 472392 107103 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n19683_11023 : Solves topDown 472392 264567 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n19683_17584 : Solves topDown 472392 422031 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_4462 : Solves topDown 157464 107103 :=
  split n19683_4462 n19683_11023 n19683_17584

private theorem n2187_88 : Solves topDown 52488 2127 :=
  split n6561_88 n6561_2275 n6561_4462

private theorem n2187_817 : Solves topDown 52488 19623 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1546 : Solves topDown 52488 37119 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_88 : Solves topDown 17496 2127 :=
  split n2187_88 n2187_817 n2187_1546

private theorem n729_331 : Solves topDown 17496 7959 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_574 : Solves topDown 17496 13791 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n243_88 : Solves topDown 5832 2127 :=
  split n729_88 n729_331 n729_574

private theorem n2187_169 : Solves topDown 52488 4071 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_898 : Solves topDown 52488 21567 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1627 : Solves topDown 52488 39063 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_169 : Solves topDown 17496 4071 :=
  split n2187_169 n2187_898 n2187_1627

private theorem n729_412 : Solves topDown 17496 9903 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_655 : Solves topDown 17496 15735 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n243_169 : Solves topDown 5832 4071 :=
  split n729_169 n729_412 n729_655

private theorem n81_7 : Solves topDown 1944 183 :=
  split n243_7 n243_88 n243_169

private theorem n2187_34 : Solves topDown 52488 831 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_763 : Solves topDown 52488 18327 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n6561_1492 : Solves topDown 157464 35823 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3679 : Solves topDown 157464 88311 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5866 : Solves topDown 157464 140799 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1492 : Solves topDown 52488 35823 :=
  split n6561_1492 n6561_3679 n6561_5866

private theorem n729_34 : Solves topDown 17496 831 :=
  split n2187_34 n2187_763 n2187_1492

private theorem n6561_277 : Solves topDown 157464 6663 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n19683_2464 : Solves topDown 472392 59151 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_9025 : Solves topDown 472392 216615 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n19683_15586 : Solves topDown 472392 374079 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n6561_2464 : Solves topDown 157464 59151 :=
  split n19683_2464 n19683_9025 n19683_15586

private theorem n6561_4651 : Solves topDown 157464 111639 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_277 : Solves topDown 52488 6663 :=
  split n6561_277 n6561_2464 n6561_4651

private theorem n2187_1006 : Solves topDown 52488 24159 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1735 : Solves topDown 52488 41655 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_277 : Solves topDown 17496 6663 :=
  split n2187_277 n2187_1006 n2187_1735

private theorem n2187_520 : Solves topDown 52488 12495 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1249 : Solves topDown 52488 29991 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1978 : Solves topDown 52488 47487 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_520 : Solves topDown 17496 12495 :=
  split n2187_520 n2187_1249 n2187_1978

private theorem n243_34 : Solves topDown 5832 831 :=
  split n729_34 n729_277 n729_520

private theorem n6561_115 : Solves topDown 157464 2775 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_2302 : Solves topDown 157464 55263 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_4489 : Solves topDown 157464 107751 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_115 : Solves topDown 52488 2775 :=
  split n6561_115 n6561_2302 n6561_4489

private theorem n2187_844 : Solves topDown 52488 20271 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1573 : Solves topDown 52488 37767 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_115 : Solves topDown 17496 2775 :=
  split n2187_115 n2187_844 n2187_1573

private theorem n2187_358 : Solves topDown 52488 8607 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1087 : Solves topDown 52488 26103 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1816 : Solves topDown 52488 43599 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_358 : Solves topDown 17496 8607 :=
  split n2187_358 n2187_1087 n2187_1816

private theorem n729_601 : Solves topDown 17496 14439 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n243_115 : Solves topDown 5832 2775 :=
  split n729_115 n729_358 n729_601

private theorem n2187_196 : Solves topDown 52488 4719 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_925 : Solves topDown 52488 22215 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1654 : Solves topDown 52488 39711 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_196 : Solves topDown 17496 4719 :=
  split n2187_196 n2187_925 n2187_1654

private theorem n2187_439 : Solves topDown 52488 10551 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1168 : Solves topDown 52488 28047 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1897 : Solves topDown 52488 45543 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_439 : Solves topDown 17496 10551 :=
  split n2187_439 n2187_1168 n2187_1897

private theorem n729_682 : Solves topDown 17496 16383 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_196 : Solves topDown 5832 4719 :=
  split n729_196 n729_439 n729_682

private theorem n81_34 : Solves topDown 1944 831 :=
  split n243_34 n243_115 n243_196

private theorem n243_61 : Solves topDown 5832 1479 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_142 : Solves topDown 52488 3423 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_871 : Solves topDown 52488 20919 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1600 : Solves topDown 52488 38415 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_142 : Solves topDown 17496 3423 :=
  split n2187_142 n2187_871 n2187_1600

private theorem n729_385 : Solves topDown 17496 9255 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_628 : Solves topDown 157464 15087 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_2815 : Solves topDown 157464 67575 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_5002 : Solves topDown 157464 120063 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_628 : Solves topDown 52488 15087 :=
  split n6561_628 n6561_2815 n6561_5002

private theorem n19683_1357 : Solves topDown 472392 32583 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_7918 : Solves topDown 472392 190047 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n19683_14479 : Solves topDown 472392 347511 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H] (by decide +kernel)

private theorem n6561_1357 : Solves topDown 157464 32583 :=
  split n19683_1357 n19683_7918 n19683_14479

private theorem n6561_3544 : Solves topDown 157464 85071 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5731 : Solves topDown 157464 137559 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1357 : Solves topDown 52488 32583 :=
  split n6561_1357 n6561_3544 n6561_5731

private theorem n2187_2086 : Solves topDown 52488 50079 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_628 : Solves topDown 17496 15087 :=
  split n2187_628 n2187_1357 n2187_2086

private theorem n243_142 : Solves topDown 5832 3423 :=
  split n729_142 n729_385 n729_628

private theorem n243_223 : Solves topDown 5832 5367 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n81_61 : Solves topDown 1944 1479 :=
  split n243_61 n243_142 n243_223

private theorem n27_7 : Solves topDown 648 183 :=
  split n81_7 n81_34 n81_61

private theorem n243_16 : Solves topDown 5832 399 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_97 : Solves topDown 52488 2343 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_826 : Solves topDown 52488 19839 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1555 : Solves topDown 52488 37335 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_97 : Solves topDown 17496 2343 :=
  split n2187_97 n2187_826 n2187_1555

private theorem n729_340 : Solves topDown 17496 8175 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_583 : Solves topDown 157464 14007 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_2770 : Solves topDown 157464 66495 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_4957 : Solves topDown 157464 118983 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_583 : Solves topDown 52488 14007 :=
  split n6561_583 n6561_2770 n6561_4957

private theorem n2187_1312 : Solves topDown 52488 31503 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_2041 : Solves topDown 157464 48999 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.Z,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_4228 : Solves topDown 157464 101487 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_6415 : Solves topDown 157464 153975 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_2041 : Solves topDown 52488 48999 :=
  split n6561_2041 n6561_4228 n6561_6415

private theorem n729_583 : Solves topDown 17496 14007 :=
  split n2187_583 n2187_1312 n2187_2041

private theorem n243_97 : Solves topDown 5832 2343 :=
  split n729_97 n729_340 n729_583

private theorem n729_178 : Solves topDown 17496 4287 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_421 : Solves topDown 52488 10119 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1150 : Solves topDown 52488 27615 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1879 : Solves topDown 157464 45111 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_4066 : Solves topDown 157464 97599 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_6253 : Solves topDown 157464 150087 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1879 : Solves topDown 52488 45111 :=
  split n6561_1879 n6561_4066 n6561_6253

private theorem n729_421 : Solves topDown 17496 10119 :=
  split n2187_421 n2187_1150 n2187_1879

private theorem n6561_664 : Solves topDown 157464 15951 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_2851 : Solves topDown 157464 68439 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5038 : Solves topDown 157464 120927 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_664 : Solves topDown 52488 15951 :=
  split n6561_664 n6561_2851 n6561_5038

private theorem n6561_1393 : Solves topDown 157464 33447 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_3580 : Solves topDown 157464 85935 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5767 : Solves topDown 157464 138423 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1393 : Solves topDown 52488 33447 :=
  split n6561_1393 n6561_3580 n6561_5767

private theorem n2187_2122 : Solves topDown 52488 50943 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_664 : Solves topDown 17496 15951 :=
  split n2187_664 n2187_1393 n2187_2122

private theorem n243_178 : Solves topDown 5832 4287 :=
  split n729_178 n729_421 n729_664

private theorem n81_16 : Solves topDown 1944 399 :=
  split n243_16 n243_97 n243_178

private theorem n729_43 : Solves topDown 17496 1047 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n2187_286 : Solves topDown 52488 6879 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1015 : Solves topDown 52488 24375 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n2187_1744 : Solves topDown 52488 41871 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.Z,.H,.I,.I] (by decide +kernel)

private theorem n729_286 : Solves topDown 17496 6879 :=
  split n2187_286 n2187_1015 n2187_1744

private theorem n2187_529 : Solves topDown 52488 12711 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1258 : Solves topDown 157464 30207 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n6561_3445 : Solves topDown 157464 82695 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_5632 : Solves topDown 157464 135183 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1258 : Solves topDown 52488 30207 :=
  split n6561_1258 n6561_3445 n6561_5632

private theorem n2187_1987 : Solves topDown 52488 47703 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_529 : Solves topDown 17496 12711 :=
  split n2187_529 n2187_1258 n2187_1987

private theorem n243_43 : Solves topDown 5832 1047 :=
  split n729_43 n729_286 n729_529

private theorem n729_124 : Solves topDown 17496 2991 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_367 : Solves topDown 52488 8823 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1096 : Solves topDown 52488 26319 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_1825 : Solves topDown 157464 43815 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_4012 : Solves topDown 157464 96303 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6199 : Solves topDown 157464 148791 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1825 : Solves topDown 52488 43815 :=
  split n6561_1825 n6561_4012 n6561_6199

private theorem n729_367 : Solves topDown 17496 8823 :=
  split n2187_367 n2187_1096 n2187_1825

private theorem n729_610 : Solves topDown 17496 14655 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n243_124 : Solves topDown 5832 2991 :=
  split n729_124 n729_367 n729_610

private theorem n2187_205 : Solves topDown 52488 4935 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_934 : Solves topDown 52488 22431 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1663 : Solves topDown 52488 39927 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_205 : Solves topDown 17496 4935 :=
  split n2187_205 n2187_934 n2187_1663

private theorem n729_448 : Solves topDown 17496 10767 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_691 : Solves topDown 52488 16599 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1420 : Solves topDown 52488 34095 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.Z,.H,.I] (by decide +kernel)

private theorem n2187_2149 : Solves topDown 52488 51591 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_691 : Solves topDown 17496 16599 :=
  split n2187_691 n2187_1420 n2187_2149

private theorem n243_205 : Solves topDown 5832 4935 :=
  split n729_205 n729_448 n729_691

private theorem n81_43 : Solves topDown 1944 1047 :=
  split n243_43 n243_124 n243_205

private theorem n729_70 : Solves topDown 17496 1695 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_313 : Solves topDown 17496 7527 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_556 : Solves topDown 17496 13359 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_70 : Solves topDown 5832 1695 :=
  split n729_70 n729_313 n729_556

private theorem n6561_151 : Solves topDown 157464 3639 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_2338 : Solves topDown 157464 56127 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n6561_4525 : Solves topDown 157464 108615 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.H] (by decide +kernel)

private theorem n2187_151 : Solves topDown 52488 3639 :=
  split n6561_151 n6561_2338 n6561_4525

private theorem n19683_880 : Solves topDown 472392 21135 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.H] (by decide +kernel)

private theorem n19683_7441 : Solves topDown 472392 178599 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n19683_14002 : Solves topDown 472392 336063 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_880 : Solves topDown 157464 21135 :=
  split n19683_880 n19683_7441 n19683_14002

private theorem n6561_3067 : Solves topDown 157464 73623 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5254 : Solves topDown 157464 126111 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_880 : Solves topDown 52488 21135 :=
  split n6561_880 n6561_3067 n6561_5254

private theorem n2187_1609 : Solves topDown 52488 38631 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.Z,.H,.H] (by decide +kernel)

private theorem n729_151 : Solves topDown 17496 3639 :=
  split n2187_151 n2187_880 n2187_1609

private theorem n729_394 : Solves topDown 17496 9471 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.Z,.H,.H] (by decide +kernel)

private theorem n2187_637 : Solves topDown 52488 15303 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H] (by decide +kernel)

private theorem n2187_1366 : Solves topDown 52488 32799 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2095 : Solves topDown 52488 50295 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_637 : Solves topDown 17496 15303 :=
  split n2187_637 n2187_1366 n2187_2095

private theorem n243_151 : Solves topDown 5832 3639 :=
  split n729_151 n729_394 n729_637

private theorem n2187_232 : Solves topDown 52488 5583 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_961 : Solves topDown 52488 23079 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1690 : Solves topDown 52488 40575 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_232 : Solves topDown 17496 5583 :=
  split n2187_232 n2187_961 n2187_1690

private theorem n2187_475 : Solves topDown 52488 11415 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_1204 : Solves topDown 157464 28911 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3391 : Solves topDown 157464 81399 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_5578 : Solves topDown 157464 133887 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1204 : Solves topDown 52488 28911 :=
  split n6561_1204 n6561_3391 n6561_5578

private theorem n2187_1933 : Solves topDown 52488 46407 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_475 : Solves topDown 17496 11415 :=
  split n2187_475 n2187_1204 n2187_1933

private theorem n2187_718 : Solves topDown 52488 17247 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1447 : Solves topDown 52488 34743 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2176 : Solves topDown 52488 52239 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_718 : Solves topDown 17496 17247 :=
  split n2187_718 n2187_1447 n2187_2176

private theorem n243_232 : Solves topDown 5832 5583 :=
  split n729_232 n729_475 n729_718

private theorem n81_70 : Solves topDown 1944 1695 :=
  split n243_70 n243_151 n243_232

private theorem n27_16 : Solves topDown 648 399 :=
  split n81_16 n81_43 n81_70

private theorem n19683_25 : Solves topDown 472392 615 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n19683_6586 : Solves topDown 472392 158079 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n19683_13147 : Solves topDown 472392 315543 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_25 : Solves topDown 157464 615 :=
  split n19683_25 n19683_6586 n19683_13147

private theorem n6561_2212 : Solves topDown 157464 53103 :=
  leaf [.O,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4399 : Solves topDown 157464 105591 :=
  leaf [.O,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_25 : Solves topDown 52488 615 :=
  split n6561_25 n6561_2212 n6561_4399

private theorem n2187_754 : Solves topDown 52488 18111 :=
  leaf [.O,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1483 : Solves topDown 52488 35607 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_25 : Solves topDown 17496 615 :=
  split n2187_25 n2187_754 n2187_1483

private theorem n2187_268 : Solves topDown 52488 6447 :=
  leaf [.O,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_997 : Solves topDown 52488 23943 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1726 : Solves topDown 52488 41439 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_268 : Solves topDown 17496 6447 :=
  split n2187_268 n2187_997 n2187_1726

private theorem n729_511 : Solves topDown 17496 12279 :=
  leaf [.O,.E,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_25 : Solves topDown 5832 615 :=
  split n729_25 n729_268 n729_511

private theorem n243_106 : Solves topDown 5832 2559 :=
  leaf [.O,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_187 : Solves topDown 52488 4503 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_916 : Solves topDown 52488 21999 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1645 : Solves topDown 52488 39495 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_187 : Solves topDown 17496 4503 :=
  split n2187_187 n2187_916 n2187_1645

private theorem n729_430 : Solves topDown 17496 10335 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_673 : Solves topDown 52488 16167 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_1402 : Solves topDown 157464 33663 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_3589 : Solves topDown 157464 86151 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5776 : Solves topDown 157464 138639 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1402 : Solves topDown 52488 33663 :=
  split n6561_1402 n6561_3589 n6561_5776

private theorem n2187_2131 : Solves topDown 52488 51159 :=
  leaf [.O,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_673 : Solves topDown 17496 16167 :=
  split n2187_673 n2187_1402 n2187_2131

private theorem n243_187 : Solves topDown 5832 4503 :=
  split n729_187 n729_430 n729_673

private theorem n81_25 : Solves topDown 1944 615 :=
  split n243_25 n243_106 n243_187

private theorem n243_52 : Solves topDown 5832 1263 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_133 : Solves topDown 17496 3207 :=
  leaf [.U,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_376 : Solves topDown 52488 9039 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1105 : Solves topDown 52488 26535 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1834 : Solves topDown 52488 44031 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_376 : Solves topDown 17496 9039 :=
  split n2187_376 n2187_1105 n2187_1834

private theorem n729_619 : Solves topDown 17496 14871 :=
  leaf [.U,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_133 : Solves topDown 5832 3207 :=
  split n729_133 n729_376 n729_619

private theorem n6561_214 : Solves topDown 157464 5151 :=
  leaf [.O,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_2401 : Solves topDown 157464 57639 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_4588 : Solves topDown 157464 110127 :=
  leaf [.O,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_214 : Solves topDown 52488 5151 :=
  split n6561_214 n6561_2401 n6561_4588

private theorem n2187_943 : Solves topDown 52488 22647 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1672 : Solves topDown 52488 40143 :=
  leaf [.O,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_214 : Solves topDown 17496 5151 :=
  split n2187_214 n2187_943 n2187_1672

private theorem n729_457 : Solves topDown 17496 10983 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_700 : Solves topDown 52488 16815 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1429 : Solves topDown 52488 34311 :=
  leaf [.U,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2158 : Solves topDown 52488 51807 :=
  leaf [.O,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_700 : Solves topDown 17496 16815 :=
  split n2187_700 n2187_1429 n2187_2158

private theorem n243_214 : Solves topDown 5832 5151 :=
  split n729_214 n729_457 n729_700

private theorem n81_52 : Solves topDown 1944 1263 :=
  split n243_52 n243_133 n243_214

private theorem n6561_79 : Solves topDown 157464 1911 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_2266 : Solves topDown 157464 54399 :=
  leaf [.O,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4453 : Solves topDown 157464 106887 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_79 : Solves topDown 52488 1911 :=
  split n6561_79 n6561_2266 n6561_4453

private theorem n2187_808 : Solves topDown 52488 19407 :=
  leaf [.O,.E,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1537 : Solves topDown 52488 36903 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_79 : Solves topDown 17496 1911 :=
  split n2187_79 n2187_808 n2187_1537

private theorem n2187_322 : Solves topDown 52488 7743 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1051 : Solves topDown 52488 25239 :=
  leaf [.O,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1780 : Solves topDown 52488 42735 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_322 : Solves topDown 17496 7743 :=
  split n2187_322 n2187_1051 n2187_1780

private theorem n729_565 : Solves topDown 17496 13575 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_79 : Solves topDown 5832 1911 :=
  split n729_79 n729_322 n729_565

private theorem n243_160 : Solves topDown 5832 3855 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_241 : Solves topDown 17496 5799 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_484 : Solves topDown 17496 11631 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_727 : Solves topDown 52488 17463 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1456 : Solves topDown 52488 34959 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2185 : Solves topDown 52488 52455 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_727 : Solves topDown 17496 17463 :=
  split n2187_727 n2187_1456 n2187_2185

private theorem n243_241 : Solves topDown 5832 5799 :=
  split n729_241 n729_484 n729_727

private theorem n81_79 : Solves topDown 1944 1911 :=
  split n243_79 n243_160 n243_241

private theorem n27_25 : Solves topDown 648 615 :=
  split n81_25 n81_52 n81_79

private theorem n9_7 : Solves topDown 216 183 :=
  split n27_7 n27_16 n27_25

private theorem n3_1 : Solves topDown 72 39 :=
  split n9_1 n9_4 n9_7

private theorem n3_2 : Solves topDown 72 63 :=
  leaf [.O,.O,.Z,.H,.I] (by decide +kernel)

theorem solved : Solves topDown 24 15 :=
  split n3_0 n3_1 n3_2

#print axioms solved
end TopDown15

namespace TopDown27

private theorem n3_0 : Solves topDown 288 27 :=
  leaf [.O,.O,.Z,.O,.H,.H] (by decide +kernel)

private theorem n729_1 : Solves topDown 69984 123 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_244 : Solves topDown 69984 23451 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_487 : Solves topDown 69984 46779 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_1 : Solves topDown 23328 123 :=
  split n729_1 n729_244 n729_487

private theorem n243_82 : Solves topDown 23328 7899 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_163 : Solves topDown 23328 15675 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_1 : Solves topDown 7776 123 :=
  split n243_1 n243_82 n243_163

private theorem n243_28 : Solves topDown 23328 2715 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_109 : Solves topDown 23328 10491 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_190 : Solves topDown 69984 18267 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_433 : Solves topDown 69984 41595 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_676 : Solves topDown 69984 64923 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_190 : Solves topDown 23328 18267 :=
  split n729_190 n729_433 n729_676

private theorem n81_28 : Solves topDown 7776 2715 :=
  split n243_28 n243_109 n243_190

private theorem n729_55 : Solves topDown 69984 5307 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_298 : Solves topDown 209952 28635 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1027 : Solves topDown 209952 98619 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1756 : Solves topDown 209952 168603 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_298 : Solves topDown 69984 28635 :=
  split n2187_298 n2187_1027 n2187_1756

private theorem n729_541 : Solves topDown 69984 51963 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_55 : Solves topDown 23328 5307 :=
  split n729_55 n729_298 n729_541

private theorem n729_136 : Solves topDown 69984 13083 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_379 : Solves topDown 69984 36411 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_622 : Solves topDown 69984 59739 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_136 : Solves topDown 23328 13083 :=
  split n729_136 n729_379 n729_622

private theorem n243_217 : Solves topDown 23328 20859 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_55 : Solves topDown 7776 5307 :=
  split n243_55 n243_136 n243_217

private theorem n27_1 : Solves topDown 2592 123 :=
  split n81_1 n81_28 n81_55

private theorem n243_10 : Solves topDown 23328 987 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_91 : Solves topDown 23328 8763 :=
  leaf [.U,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_172 : Solves topDown 23328 16539 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_10 : Solves topDown 7776 987 :=
  split n243_10 n243_91 n243_172

private theorem n81_37 : Solves topDown 7776 3579 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_64 : Solves topDown 23328 6171 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_145 : Solves topDown 209952 13947 :=
  leaf [.U,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_874 : Solves topDown 209952 83931 :=
  leaf [.U,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1603 : Solves topDown 209952 153915 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_145 : Solves topDown 69984 13947 :=
  split n2187_145 n2187_874 n2187_1603

private theorem n729_388 : Solves topDown 69984 37275 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_631 : Solves topDown 69984 60603 :=
  leaf [.U,.E,.Z,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_145 : Solves topDown 23328 13947 :=
  split n729_145 n729_388 n729_631

private theorem n243_226 : Solves topDown 23328 21723 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_64 : Solves topDown 7776 6171 :=
  split n243_64 n243_145 n243_226

private theorem n27_10 : Solves topDown 2592 987 :=
  split n81_10 n81_37 n81_64

private theorem n729_19 : Solves topDown 69984 1851 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_262 : Solves topDown 69984 25179 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_505 : Solves topDown 69984 48507 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_19 : Solves topDown 23328 1851 :=
  split n729_19 n729_262 n729_505

private theorem n243_100 : Solves topDown 23328 9627 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_181 : Solves topDown 69984 17403 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_424 : Solves topDown 69984 40731 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_667 : Solves topDown 69984 64059 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_181 : Solves topDown 23328 17403 :=
  split n729_181 n729_424 n729_667

private theorem n81_19 : Solves topDown 7776 1851 :=
  split n243_19 n243_100 n243_181

private theorem n81_46 : Solves topDown 7776 4443 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_73 : Solves topDown 23328 7035 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_154 : Solves topDown 69984 14811 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_397 : Solves topDown 69984 38139 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_640 : Solves topDown 69984 61467 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_154 : Solves topDown 23328 14811 :=
  split n729_154 n729_397 n729_640

private theorem n729_235 : Solves topDown 69984 22587 :=
  leaf [.U,.E,.I,.I,.U,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_478 : Solves topDown 69984 45915 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_721 : Solves topDown 209952 69243 :=
  leaf [.U,.E,.I,.I,.U,.E,.I,.I,.Z,.H,.I,.I] (by decide +kernel)

private theorem n2187_1450 : Solves topDown 209952 139227 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2179 : Solves topDown 209952 209211 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_721 : Solves topDown 69984 69243 :=
  split n2187_721 n2187_1450 n2187_2179

private theorem n243_235 : Solves topDown 23328 22587 :=
  split n729_235 n729_478 n729_721

private theorem n81_73 : Solves topDown 7776 7035 :=
  split n243_73 n243_154 n243_235

private theorem n27_19 : Solves topDown 2592 1851 :=
  split n81_19 n81_46 n81_73

private theorem n9_1 : Solves topDown 864 123 :=
  split n27_1 n27_10 n27_19

private theorem n243_4 : Solves topDown 23328 411 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_85 : Solves topDown 23328 8187 :=
  leaf [.U,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_166 : Solves topDown 209952 15963 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_895 : Solves topDown 209952 85947 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1624 : Solves topDown 209952 155931 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_166 : Solves topDown 69984 15963 :=
  split n2187_166 n2187_895 n2187_1624

private theorem n729_409 : Solves topDown 69984 39291 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_652 : Solves topDown 209952 62619 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1381 : Solves topDown 209952 132603 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2110 : Solves topDown 209952 202587 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_652 : Solves topDown 69984 62619 :=
  split n2187_652 n2187_1381 n2187_2110

private theorem n243_166 : Solves topDown 23328 15963 :=
  split n729_166 n729_409 n729_652

private theorem n81_4 : Solves topDown 7776 411 :=
  split n243_4 n243_85 n243_166

private theorem n243_31 : Solves topDown 23328 3003 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_112 : Solves topDown 23328 10779 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_193 : Solves topDown 23328 18555 :=
  leaf [.U,.E,.I,.I,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n81_31 : Solves topDown 7776 3003 :=
  split n243_31 n243_112 n243_193

private theorem n81_58 : Solves topDown 7776 5595 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_4 : Solves topDown 2592 411 :=
  split n81_4 n81_31 n81_58

private theorem n27_13 : Solves topDown 2592 1275 :=
  leaf [.U,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_22 : Solves topDown 69984 2139 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_265 : Solves topDown 69984 25467 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_508 : Solves topDown 69984 48795 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_22 : Solves topDown 23328 2139 :=
  split n729_22 n729_265 n729_508

private theorem n729_103 : Solves topDown 69984 9915 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_346 : Solves topDown 69984 33243 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_589 : Solves topDown 69984 56571 :=
  leaf [.U,.E,.I,.I,.U,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_103 : Solves topDown 23328 9915 :=
  split n729_103 n729_346 n729_589

private theorem n729_184 : Solves topDown 69984 17691 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_427 : Solves topDown 69984 41019 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_670 : Solves topDown 69984 64347 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_184 : Solves topDown 23328 17691 :=
  split n729_184 n729_427 n729_670

private theorem n81_22 : Solves topDown 7776 2139 :=
  split n243_22 n243_103 n243_184

private theorem n81_49 : Solves topDown 7776 4731 :=
  leaf [.U,.E,.I,.Z,.H,.H] (by decide +kernel)

private theorem n243_76 : Solves topDown 23328 7323 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_157 : Solves topDown 23328 15099 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_238 : Solves topDown 69984 22875 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_481 : Solves topDown 69984 46203 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_724 : Solves topDown 69984 69531 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_238 : Solves topDown 23328 22875 :=
  split n729_238 n729_481 n729_724

private theorem n81_76 : Solves topDown 7776 7323 :=
  split n243_76 n243_157 n243_238

private theorem n27_22 : Solves topDown 2592 2139 :=
  split n81_22 n81_49 n81_76

private theorem n9_4 : Solves topDown 864 411 :=
  split n27_4 n27_13 n27_22

private theorem n243_7 : Solves topDown 23328 699 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_88 : Solves topDown 69984 8475 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_331 : Solves topDown 69984 31803 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_574 : Solves topDown 69984 55131 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_88 : Solves topDown 23328 8475 :=
  split n729_88 n729_331 n729_574

private theorem n729_169 : Solves topDown 69984 16251 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_412 : Solves topDown 69984 39579 :=
  leaf [.U,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_655 : Solves topDown 69984 62907 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_169 : Solves topDown 23328 16251 :=
  split n729_169 n729_412 n729_655

private theorem n81_7 : Solves topDown 7776 699 :=
  split n243_7 n243_88 n243_169

private theorem n2187_34 : Solves topDown 209952 3291 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_763 : Solves topDown 209952 73275 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n2187_1492 : Solves topDown 209952 143259 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.I,.I,.I,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_34 : Solves topDown 69984 3291 :=
  split n2187_34 n2187_763 n2187_1492

private theorem n2187_277 : Solves topDown 209952 26619 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1006 : Solves topDown 209952 96603 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_1735 : Solves topDown 209952 166587 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_277 : Solves topDown 69984 26619 :=
  split n2187_277 n2187_1006 n2187_1735

private theorem n729_520 : Solves topDown 69984 49947 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_34 : Solves topDown 23328 3291 :=
  split n729_34 n729_277 n729_520

private theorem n2187_115 : Solves topDown 209952 11067 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_844 : Solves topDown 209952 81051 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1573 : Solves topDown 209952 151035 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_115 : Solves topDown 69984 11067 :=
  split n2187_115 n2187_844 n2187_1573

private theorem n729_358 : Solves topDown 69984 34395 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_601 : Solves topDown 69984 57723 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_115 : Solves topDown 23328 11067 :=
  split n729_115 n729_358 n729_601

private theorem n729_196 : Solves topDown 69984 18843 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_439 : Solves topDown 209952 42171 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n2187_1168 : Solves topDown 209952 112155 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1897 : Solves topDown 209952 182139 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n729_439 : Solves topDown 69984 42171 :=
  split n2187_439 n2187_1168 n2187_1897

private theorem n729_682 : Solves topDown 69984 65499 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_196 : Solves topDown 23328 18843 :=
  split n729_196 n729_439 n729_682

private theorem n81_34 : Solves topDown 7776 3291 :=
  split n243_34 n243_115 n243_196

private theorem n729_61 : Solves topDown 69984 5883 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_304 : Solves topDown 69984 29211 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_547 : Solves topDown 69984 52539 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_61 : Solves topDown 23328 5883 :=
  split n729_61 n729_304 n729_547

private theorem n243_142 : Solves topDown 23328 13659 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_223 : Solves topDown 23328 21435 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_61 : Solves topDown 7776 5883 :=
  split n243_61 n243_142 n243_223

private theorem n27_7 : Solves topDown 2592 699 :=
  split n81_7 n81_34 n81_61

private theorem n27_16 : Solves topDown 2592 1563 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_25 : Solves topDown 69984 2427 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_268 : Solves topDown 69984 25755 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_511 : Solves topDown 69984 49083 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_25 : Solves topDown 23328 2427 :=
  split n729_25 n729_268 n729_511

private theorem n243_106 : Solves topDown 23328 10203 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_187 : Solves topDown 23328 17979 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_25 : Solves topDown 7776 2427 :=
  split n243_25 n243_106 n243_187

private theorem n243_52 : Solves topDown 23328 5019 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_133 : Solves topDown 69984 12795 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_376 : Solves topDown 69984 36123 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_619 : Solves topDown 69984 59451 :=
  leaf [.U,.E,.I,.I,.E,.I,.Z,.H,.H] (by decide +kernel)

private theorem n243_133 : Solves topDown 23328 12795 :=
  split n729_133 n729_376 n729_619

private theorem n243_214 : Solves topDown 23328 20571 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n81_52 : Solves topDown 7776 5019 :=
  split n243_52 n243_133 n243_214

private theorem n243_79 : Solves topDown 23328 7611 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_160 : Solves topDown 23328 15387 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_241 : Solves topDown 23328 23163 :=
  leaf [.U,.E,.I,.I,.E,.Z,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_79 : Solves topDown 7776 7611 :=
  split n243_79 n243_160 n243_241

private theorem n27_25 : Solves topDown 2592 2427 :=
  split n81_25 n81_52 n81_79

private theorem n9_7 : Solves topDown 864 699 :=
  split n27_7 n27_16 n27_25

private theorem n3_1 : Solves topDown 288 123 :=
  split n9_1 n9_4 n9_7

private theorem n243_2 : Solves topDown 23328 219 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_83 : Solves topDown 23328 7995 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_164 : Solves topDown 23328 15771 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n81_2 : Solves topDown 7776 219 :=
  split n243_2 n243_83 n243_164

private theorem n243_29 : Solves topDown 23328 2811 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_110 : Solves topDown 23328 10587 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_191 : Solves topDown 69984 18363 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_434 : Solves topDown 69984 41691 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_677 : Solves topDown 69984 65019 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_191 : Solves topDown 23328 18363 :=
  split n729_191 n729_434 n729_677

private theorem n81_29 : Solves topDown 7776 2811 :=
  split n243_29 n243_110 n243_191

private theorem n81_56 : Solves topDown 7776 5403 :=
  leaf [.O,.E,.E,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n27_2 : Solves topDown 2592 219 :=
  split n81_2 n81_29 n81_56

private theorem n729_11 : Solves topDown 69984 1083 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_254 : Solves topDown 69984 24411 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_497 : Solves topDown 69984 47739 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_11 : Solves topDown 23328 1083 :=
  split n729_11 n729_254 n729_497

private theorem n243_92 : Solves topDown 23328 8859 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_173 : Solves topDown 23328 16635 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_11 : Solves topDown 7776 1083 :=
  split n243_11 n243_92 n243_173

private theorem n729_38 : Solves topDown 69984 3675 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_281 : Solves topDown 69984 27003 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_524 : Solves topDown 69984 50331 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.I,.I,.E,.I,.I] (by decide +kernel)

private theorem n243_38 : Solves topDown 23328 3675 :=
  split n729_38 n729_281 n729_524

private theorem n243_119 : Solves topDown 23328 11451 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_200 : Solves topDown 23328 19227 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n81_38 : Solves topDown 7776 3675 :=
  split n243_38 n243_119 n243_200

private theorem n81_65 : Solves topDown 7776 6267 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_11 : Solves topDown 2592 1083 :=
  split n81_11 n81_38 n81_65

private theorem n243_20 : Solves topDown 23328 1947 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_101 : Solves topDown 69984 9723 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_344 : Solves topDown 69984 33051 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_587 : Solves topDown 69984 56379 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_101 : Solves topDown 23328 9723 :=
  split n729_101 n729_344 n729_587

private theorem n729_182 : Solves topDown 69984 17499 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_425 : Solves topDown 209952 40827 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1154 : Solves topDown 209952 110811 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1883 : Solves topDown 209952 180795 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_425 : Solves topDown 69984 40827 :=
  split n2187_425 n2187_1154 n2187_1883

private theorem n729_668 : Solves topDown 69984 64155 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_182 : Solves topDown 23328 17499 :=
  split n729_182 n729_425 n729_668

private theorem n81_20 : Solves topDown 7776 1947 :=
  split n243_20 n243_101 n243_182

private theorem n81_47 : Solves topDown 7776 4539 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_74 : Solves topDown 7776 7131 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_20 : Solves topDown 2592 1947 :=
  split n81_20 n81_47 n81_74

private theorem n9_2 : Solves topDown 864 219 :=
  split n27_2 n27_11 n27_20

private theorem n81_5 : Solves topDown 7776 507 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_32 : Solves topDown 7776 3099 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_59 : Solves topDown 23328 5691 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_140 : Solves topDown 23328 13467 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_221 : Solves topDown 23328 21243 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I,.U,.O,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_59 : Solves topDown 7776 5691 :=
  split n243_59 n243_140 n243_221

private theorem n27_5 : Solves topDown 2592 507 :=
  split n81_5 n81_32 n81_59

private theorem n243_14 : Solves topDown 23328 1371 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H] (by decide +kernel)

private theorem n243_95 : Solves topDown 23328 9147 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_176 : Solves topDown 23328 16923 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_14 : Solves topDown 7776 1371 :=
  split n243_14 n243_95 n243_176

private theorem n81_41 : Solves topDown 7776 3963 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_68 : Solves topDown 69984 6555 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_311 : Solves topDown 69984 29883 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.H,.H] (by decide +kernel)

private theorem n729_554 : Solves topDown 69984 53211 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_68 : Solves topDown 23328 6555 :=
  split n729_68 n729_311 n729_554

private theorem n243_149 : Solves topDown 23328 14331 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H] (by decide +kernel)

private theorem n243_230 : Solves topDown 23328 22107 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.H,.H] (by decide +kernel)

private theorem n81_68 : Solves topDown 7776 6555 :=
  split n243_68 n243_149 n243_230

private theorem n27_14 : Solves topDown 2592 1371 :=
  split n81_14 n81_41 n81_68

private theorem n27_23 : Solves topDown 2592 2235 :=
  leaf [.O,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n9_5 : Solves topDown 864 507 :=
  split n27_5 n27_14 n27_23

private theorem n27_8 : Solves topDown 2592 795 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_17 : Solves topDown 7776 1659 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n243_44 : Solves topDown 23328 4251 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_125 : Solves topDown 23328 12027 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_206 : Solves topDown 23328 19803 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_44 : Solves topDown 7776 4251 :=
  split n243_44 n243_125 n243_206

private theorem n243_71 : Solves topDown 23328 6843 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_152 : Solves topDown 23328 14619 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.Z,.H,.I,.I] (by decide +kernel)

private theorem n243_233 : Solves topDown 23328 22395 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n81_71 : Solves topDown 7776 6843 :=
  split n243_71 n243_152 n243_233

private theorem n27_17 : Solves topDown 2592 1659 :=
  split n81_17 n81_44 n81_71

private theorem n81_26 : Solves topDown 7776 2523 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_53 : Solves topDown 23328 5115 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_134 : Solves topDown 23328 12891 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n729_215 : Solves topDown 69984 20667 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_458 : Solves topDown 209952 43995 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1187 : Solves topDown 209952 113979 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_1916 : Solves topDown 209952 183963 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_458 : Solves topDown 69984 43995 :=
  split n2187_458 n2187_1187 n2187_1916

private theorem n729_701 : Solves topDown 69984 67323 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_215 : Solves topDown 23328 20667 :=
  split n729_215 n729_458 n729_701

private theorem n81_53 : Solves topDown 7776 5115 :=
  split n243_53 n243_134 n243_215

private theorem n81_80 : Solves topDown 7776 7707 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.Z,.H,.I] (by decide +kernel)

private theorem n27_26 : Solves topDown 2592 2523 :=
  split n81_26 n81_53 n81_80

private theorem n9_8 : Solves topDown 864 795 :=
  split n27_8 n27_17 n27_26

private theorem n3_2 : Solves topDown 288 219 :=
  split n9_2 n9_5 n9_8

theorem solved : Solves topDown 96 27 :=
  split n3_0 n3_1 n3_2

#print axioms solved
end TopDown27

namespace TopDown91

private theorem n9_0 : Solves topDown 864 91 :=
  leaf [.O,.E,.E,.Z,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_3 : Solves topDown 69984 379 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_246 : Solves topDown 69984 23707 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_489 : Solves topDown 69984 47035 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_3 : Solves topDown 23328 379 :=
  split n729_3 n729_246 n729_489

private theorem n729_84 : Solves topDown 69984 8155 :=
  leaf [.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_327 : Solves topDown 69984 31483 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_570 : Solves topDown 69984 54811 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_84 : Solves topDown 23328 8155 :=
  split n729_84 n729_327 n729_570

private theorem n243_165 : Solves topDown 23328 15931 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_3 : Solves topDown 7776 379 :=
  split n243_3 n243_84 n243_165

private theorem n243_30 : Solves topDown 23328 2971 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_111 : Solves topDown 23328 10747 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_192 : Solves topDown 69984 18523 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_435 : Solves topDown 209952 41851 :=
  leaf [.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1164 : Solves topDown 209952 111835 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1893 : Solves topDown 209952 181819 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_435 : Solves topDown 69984 41851 :=
  split n2187_435 n2187_1164 n2187_1893

private theorem n729_678 : Solves topDown 69984 65179 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_192 : Solves topDown 23328 18523 :=
  split n729_192 n729_435 n729_678

private theorem n81_30 : Solves topDown 7776 2971 :=
  split n243_30 n243_111 n243_192

private theorem n729_57 : Solves topDown 69984 5563 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_300 : Solves topDown 69984 28891 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_543 : Solves topDown 69984 52219 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_57 : Solves topDown 23328 5563 :=
  split n729_57 n729_300 n729_543

private theorem n243_138 : Solves topDown 23328 13339 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_219 : Solves topDown 23328 21115 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_57 : Solves topDown 7776 5563 :=
  split n243_57 n243_138 n243_219

private theorem n27_3 : Solves topDown 2592 379 :=
  split n81_3 n81_30 n81_57

private theorem n27_12 : Solves topDown 2592 1243 :=
  leaf [.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_21 : Solves topDown 69984 2107 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_264 : Solves topDown 69984 25435 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_507 : Solves topDown 209952 48763 :=
  leaf [.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1236 : Solves topDown 209952 118747 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1965 : Solves topDown 209952 188731 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_507 : Solves topDown 69984 48763 :=
  split n2187_507 n2187_1236 n2187_1965

private theorem n243_21 : Solves topDown 23328 2107 :=
  split n729_21 n729_264 n729_507

private theorem n243_102 : Solves topDown 23328 9883 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_183 : Solves topDown 23328 17659 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_21 : Solves topDown 7776 2107 :=
  split n243_21 n243_102 n243_183

private theorem n243_48 : Solves topDown 23328 4699 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_129 : Solves topDown 23328 12475 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_210 : Solves topDown 23328 20251 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_48 : Solves topDown 7776 4699 :=
  split n243_48 n243_129 n243_210

private theorem n729_75 : Solves topDown 69984 7291 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_318 : Solves topDown 69984 30619 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_561 : Solves topDown 69984 53947 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_75 : Solves topDown 23328 7291 :=
  split n729_75 n729_318 n729_561

private theorem n729_156 : Solves topDown 69984 15067 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_399 : Solves topDown 69984 38395 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_642 : Solves topDown 69984 61723 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_156 : Solves topDown 23328 15067 :=
  split n729_156 n729_399 n729_642

private theorem n243_237 : Solves topDown 23328 22843 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_75 : Solves topDown 7776 7291 :=
  split n243_75 n243_156 n243_237

private theorem n27_21 : Solves topDown 2592 2107 :=
  split n81_21 n81_48 n81_75

private theorem n9_3 : Solves topDown 864 379 :=
  split n27_3 n27_12 n27_21

private theorem n729_6 : Solves topDown 69984 667 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_249 : Solves topDown 69984 23995 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_492 : Solves topDown 69984 47323 :=
  leaf [.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_6 : Solves topDown 23328 667 :=
  split n729_6 n729_249 n729_492

private theorem n729_87 : Solves topDown 69984 8443 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_330 : Solves topDown 69984 31771 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_573 : Solves topDown 69984 55099 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_87 : Solves topDown 23328 8443 :=
  split n729_87 n729_330 n729_573

private theorem n729_168 : Solves topDown 69984 16219 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_411 : Solves topDown 69984 39547 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_654 : Solves topDown 69984 62875 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_168 : Solves topDown 23328 16219 :=
  split n729_168 n729_411 n729_654

private theorem n81_6 : Solves topDown 7776 667 :=
  split n243_6 n243_87 n243_168

private theorem n81_33 : Solves topDown 7776 3259 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_60 : Solves topDown 23328 5851 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_141 : Solves topDown 23328 13627 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_222 : Solves topDown 69984 21403 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n729_465 : Solves topDown 69984 44731 :=
  leaf [.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_708 : Solves topDown 69984 68059 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_222 : Solves topDown 23328 21403 :=
  split n729_222 n729_465 n729_708

private theorem n81_60 : Solves topDown 7776 5851 :=
  split n243_60 n243_141 n243_222

private theorem n27_6 : Solves topDown 2592 667 :=
  split n81_6 n81_33 n81_60

private theorem n243_15 : Solves topDown 23328 1531 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_96 : Solves topDown 23328 9307 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_177 : Solves topDown 23328 17083 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n81_15 : Solves topDown 7776 1531 :=
  split n243_15 n243_96 n243_177

private theorem n2187_42 : Solves topDown 209952 4123 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_771 : Solves topDown 209952 74107 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1500 : Solves topDown 209952 144091 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_42 : Solves topDown 69984 4123 :=
  split n2187_42 n2187_771 n2187_1500

private theorem n729_285 : Solves topDown 69984 27451 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_528 : Solves topDown 69984 50779 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_42 : Solves topDown 23328 4123 :=
  split n729_42 n729_285 n729_528

private theorem n243_123 : Solves topDown 23328 11899 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_204 : Solves topDown 23328 19675 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_42 : Solves topDown 7776 4123 :=
  split n243_42 n243_123 n243_204

private theorem n243_69 : Solves topDown 23328 6715 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_150 : Solves topDown 23328 14491 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_231 : Solves topDown 23328 22267 :=
  leaf [.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_69 : Solves topDown 7776 6715 :=
  split n243_69 n243_150 n243_231

private theorem n27_15 : Solves topDown 2592 1531 :=
  split n81_15 n81_42 n81_69

private theorem n81_24 : Solves topDown 7776 2395 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_51 : Solves topDown 23328 4987 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_132 : Solves topDown 23328 12763 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_213 : Solves topDown 23328 20539 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_51 : Solves topDown 7776 4987 :=
  split n243_51 n243_132 n243_213

private theorem n81_78 : Solves topDown 7776 7579 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_24 : Solves topDown 2592 2395 :=
  split n81_24 n81_51 n81_78

private theorem n9_6 : Solves topDown 864 667 :=
  split n27_6 n27_15 n27_24

private theorem n3_0 : Solves topDown 288 91 :=
  split n9_0 n9_3 n9_6

private theorem n243_1 : Solves topDown 23328 187 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_82 : Solves topDown 23328 7963 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_163 : Solves topDown 23328 15739 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_1 : Solves topDown 7776 187 :=
  split n243_1 n243_82 n243_163

private theorem n243_28 : Solves topDown 23328 2779 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_109 : Solves topDown 69984 10555 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.I,.E,.I,.I] (by decide +kernel)

private theorem n729_352 : Solves topDown 69984 33883 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_595 : Solves topDown 69984 57211 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_109 : Solves topDown 23328 10555 :=
  split n729_109 n729_352 n729_595

private theorem n729_190 : Solves topDown 69984 18331 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_433 : Solves topDown 69984 41659 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_676 : Solves topDown 69984 64987 :=
  leaf [.E,.I,.U,.E,.I,.I,.Z,.H,.I] (by decide +kernel)

private theorem n243_190 : Solves topDown 23328 18331 :=
  split n729_190 n729_433 n729_676

private theorem n81_28 : Solves topDown 7776 2779 :=
  split n243_28 n243_109 n243_190

private theorem n81_55 : Solves topDown 7776 5371 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n27_1 : Solves topDown 2592 187 :=
  split n81_1 n81_28 n81_55

private theorem n243_10 : Solves topDown 23328 1051 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_91 : Solves topDown 23328 8827 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_172 : Solves topDown 23328 16603 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_10 : Solves topDown 7776 1051 :=
  split n243_10 n243_91 n243_172

private theorem n243_37 : Solves topDown 23328 3643 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_118 : Solves topDown 23328 11419 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_199 : Solves topDown 23328 19195 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_37 : Solves topDown 7776 3643 :=
  split n243_37 n243_118 n243_199

private theorem n243_64 : Solves topDown 23328 6235 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_145 : Solves topDown 23328 14011 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_226 : Solves topDown 23328 21787 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_64 : Solves topDown 7776 6235 :=
  split n243_64 n243_145 n243_226

private theorem n27_10 : Solves topDown 2592 1051 :=
  split n81_10 n81_37 n81_64

private theorem n729_19 : Solves topDown 69984 1915 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_262 : Solves topDown 69984 25243 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_505 : Solves topDown 69984 48571 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_19 : Solves topDown 23328 1915 :=
  split n729_19 n729_262 n729_505

private theorem n243_100 : Solves topDown 23328 9691 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_181 : Solves topDown 23328 17467 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_19 : Solves topDown 7776 1915 :=
  split n243_19 n243_100 n243_181

private theorem n243_46 : Solves topDown 23328 4507 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_127 : Solves topDown 23328 12283 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_208 : Solves topDown 23328 20059 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_46 : Solves topDown 7776 4507 :=
  split n243_46 n243_127 n243_208

private theorem n243_73 : Solves topDown 23328 7099 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_154 : Solves topDown 69984 14875 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_397 : Solves topDown 69984 38203 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_640 : Solves topDown 69984 61531 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_154 : Solves topDown 23328 14875 :=
  split n729_154 n729_397 n729_640

private theorem n243_235 : Solves topDown 23328 22651 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_73 : Solves topDown 7776 7099 :=
  split n243_73 n243_154 n243_235

private theorem n27_19 : Solves topDown 2592 1915 :=
  split n81_19 n81_46 n81_73

private theorem n9_1 : Solves topDown 864 187 :=
  split n27_1 n27_10 n27_19

private theorem n243_4 : Solves topDown 23328 475 :=
  leaf [.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_85 : Solves topDown 23328 8251 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_166 : Solves topDown 23328 16027 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_4 : Solves topDown 7776 475 :=
  split n243_4 n243_85 n243_166

private theorem n729_31 : Solves topDown 69984 3067 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.I] (by decide +kernel)

private theorem n729_274 : Solves topDown 69984 26395 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_517 : Solves topDown 69984 49723 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n243_31 : Solves topDown 23328 3067 :=
  split n729_31 n729_274 n729_517

private theorem n2187_112 : Solves topDown 209952 10843 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_841 : Solves topDown 209952 80827 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1570 : Solves topDown 209952 150811 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_112 : Solves topDown 69984 10843 :=
  split n2187_112 n2187_841 n2187_1570

private theorem n729_355 : Solves topDown 69984 34171 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_598 : Solves topDown 69984 57499 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_112 : Solves topDown 23328 10843 :=
  split n729_112 n729_355 n729_598

private theorem n729_193 : Solves topDown 69984 18619 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.I] (by decide +kernel)

private theorem n729_436 : Solves topDown 69984 41947 :=
  leaf [.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_679 : Solves topDown 69984 65275 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_193 : Solves topDown 23328 18619 :=
  split n729_193 n729_436 n729_679

private theorem n81_31 : Solves topDown 7776 3067 :=
  split n243_31 n243_112 n243_193

private theorem n243_58 : Solves topDown 23328 5659 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n243_139 : Solves topDown 23328 13435 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_220 : Solves topDown 23328 21211 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_58 : Solves topDown 7776 5659 :=
  split n243_58 n243_139 n243_220

private theorem n27_4 : Solves topDown 2592 475 :=
  split n81_4 n81_31 n81_58

private theorem n81_13 : Solves topDown 7776 1339 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_40 : Solves topDown 7776 3931 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_67 : Solves topDown 69984 6523 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_310 : Solves topDown 69984 29851 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_553 : Solves topDown 69984 53179 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_67 : Solves topDown 23328 6523 :=
  split n729_67 n729_310 n729_553

private theorem n243_148 : Solves topDown 23328 14299 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_229 : Solves topDown 69984 22075 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_472 : Solves topDown 69984 45403 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_715 : Solves topDown 69984 68731 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_229 : Solves topDown 23328 22075 :=
  split n729_229 n729_472 n729_715

private theorem n81_67 : Solves topDown 7776 6523 :=
  split n243_67 n243_148 n243_229

private theorem n27_13 : Solves topDown 2592 1339 :=
  split n81_13 n81_40 n81_67

private theorem n81_22 : Solves topDown 7776 2203 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_49 : Solves topDown 7776 4795 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n243_76 : Solves topDown 23328 7387 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_157 : Solves topDown 23328 15163 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_238 : Solves topDown 69984 22939 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_481 : Solves topDown 69984 46267 :=
  leaf [.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_724 : Solves topDown 69984 69595 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n243_238 : Solves topDown 23328 22939 :=
  split n729_238 n729_481 n729_724

private theorem n81_76 : Solves topDown 7776 7387 :=
  split n243_76 n243_157 n243_238

private theorem n27_22 : Solves topDown 2592 2203 :=
  split n81_22 n81_49 n81_76

private theorem n9_4 : Solves topDown 864 475 :=
  split n27_4 n27_13 n27_22

private theorem n27_7 : Solves topDown 2592 763 :=
  leaf [.E,.I,.U,.O,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_16 : Solves topDown 23328 1627 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_97 : Solves topDown 23328 9403 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_178 : Solves topDown 23328 17179 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_16 : Solves topDown 7776 1627 :=
  split n243_16 n243_97 n243_178

private theorem n81_43 : Solves topDown 7776 4219 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_70 : Solves topDown 7776 6811 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n27_16 : Solves topDown 2592 1627 :=
  split n81_16 n81_43 n81_70

private theorem n81_25 : Solves topDown 7776 2491 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_52 : Solves topDown 7776 5083 :=
  leaf [.E,.I,.U,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_79 : Solves topDown 7776 7675 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.Z,.H,.I,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n27_25 : Solves topDown 2592 2491 :=
  split n81_25 n81_52 n81_79

private theorem n9_7 : Solves topDown 864 763 :=
  split n27_7 n27_16 n27_25

private theorem n3_1 : Solves topDown 288 187 :=
  split n9_1 n9_4 n9_7

private theorem n3_2 : Solves topDown 288 283 :=
  leaf [.E,.I,.I] (by decide +kernel)

theorem solved : Solves topDown 96 91 :=
  split n3_0 n3_1 n3_2

#print axioms solved
end TopDown91

end CollatzConjecture.PowerAdjacentWalk
