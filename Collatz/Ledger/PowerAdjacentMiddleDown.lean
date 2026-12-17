import Collatz.Ledger.PowerAdjacentWalk

/-!
# Adjacent payments on the middle set in the down direction

Generated from exact paths by h1_adjacent_lean.py.
All numerical comparisons and path splits are kernel checked.
-/
namespace CollatzConjecture.PowerAdjacentWalk
set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

abbrev middleDown : Scheme := ⟨.middle, 9750, false, true⟩

namespace MiddleDown7

private theorem n243_0 : Solves middleDown 5832 7 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_81 : Solves middleDown 17496 1951 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_324 : Solves middleDown 17496 7783 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_567 : Solves middleDown 17496 13615 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_81 : Solves middleDown 5832 1951 :=
  split n729_81 n729_324 n729_567

private theorem n243_162 : Solves middleDown 5832 3895 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_0 : Solves middleDown 1944 7 :=
  split n243_0 n243_81 n243_162

private theorem n243_27 : Solves middleDown 5832 655 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_108 : Solves middleDown 5832 2599 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_189 : Solves middleDown 17496 4543 :=
  leaf [.E,.I,.U,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_432 : Solves middleDown 17496 10375 :=
  leaf [.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_675 : Solves middleDown 17496 16207 :=
  leaf [.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_189 : Solves middleDown 5832 4543 :=
  split n729_189 n729_432 n729_675

private theorem n81_27 : Solves middleDown 1944 655 :=
  split n243_27 n243_108 n243_189

private theorem n243_54 : Solves middleDown 5832 1303 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_135 : Solves middleDown 17496 3247 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_378 : Solves middleDown 17496 9079 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_621 : Solves middleDown 17496 14911 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_135 : Solves middleDown 5832 3247 :=
  split n729_135 n729_378 n729_621

private theorem n243_216 : Solves middleDown 5832 5191 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_54 : Solves middleDown 1944 1303 :=
  split n243_54 n243_135 n243_216

private theorem n27_0 : Solves middleDown 648 7 :=
  split n81_0 n81_27 n81_54

private theorem n729_9 : Solves middleDown 17496 223 :=
  leaf [.E,.I,.U,.O,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_252 : Solves middleDown 17496 6055 :=
  leaf [.E,.I,.U,.O,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_495 : Solves middleDown 52488 11887 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1224 : Solves middleDown 52488 29383 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1953 : Solves middleDown 52488 46879 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_495 : Solves middleDown 17496 11887 :=
  split n2187_495 n2187_1224 n2187_1953

private theorem n243_9 : Solves middleDown 5832 223 :=
  split n729_9 n729_252 n729_495

private theorem n243_90 : Solves middleDown 5832 2167 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_171 : Solves middleDown 5832 4111 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_9 : Solves middleDown 1944 223 :=
  split n243_9 n243_90 n243_171

private theorem n81_36 : Solves middleDown 1944 871 :=
  leaf [.E,.I,.U,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_63 : Solves middleDown 1944 1519 :=
  leaf [.E,.I,.U,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n27_9 : Solves middleDown 648 223 :=
  split n81_9 n81_36 n81_63

private theorem n243_18 : Solves middleDown 5832 439 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_99 : Solves middleDown 5832 2383 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_180 : Solves middleDown 5832 4327 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_18 : Solves middleDown 1944 439 :=
  split n243_18 n243_99 n243_180

private theorem n81_45 : Solves middleDown 1944 1087 :=
  leaf [.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_72 : Solves middleDown 1944 1735 :=
  leaf [.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_18 : Solves middleDown 648 439 :=
  split n81_18 n81_45 n81_72

private theorem n9_0 : Solves middleDown 216 7 :=
  split n27_0 n27_9 n27_18

private theorem n729_3 : Solves middleDown 17496 79 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_246 : Solves middleDown 17496 5911 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_489 : Solves middleDown 17496 11743 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_3 : Solves middleDown 5832 79 :=
  split n729_3 n729_246 n729_489

private theorem n729_84 : Solves middleDown 17496 2023 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n729_327 : Solves middleDown 17496 7855 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_570 : Solves middleDown 17496 13687 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n243_84 : Solves middleDown 5832 2023 :=
  split n729_84 n729_327 n729_570

private theorem n2187_165 : Solves middleDown 52488 3967 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_894 : Solves middleDown 157464 21463 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3081 : Solves middleDown 157464 73951 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5268 : Solves middleDown 157464 126439 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_894 : Solves middleDown 52488 21463 :=
  split n6561_894 n6561_3081 n6561_5268

private theorem n2187_1623 : Solves middleDown 52488 38959 :=
  leaf [.E,.I,.U,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.Z,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_165 : Solves middleDown 17496 3967 :=
  split n2187_165 n2187_894 n2187_1623

private theorem n2187_408 : Solves middleDown 52488 9799 :=
  leaf [.E,.I,.U,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.Z,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1137 : Solves middleDown 52488 27295 :=
  leaf [.E,.I,.U,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.Z,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1866 : Solves middleDown 157464 44791 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4053 : Solves middleDown 157464 97279 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_6240 : Solves middleDown 472392 149767 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n19683_12801 : Solves middleDown 472392 307231 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_19362 : Solves middleDown 472392 464695 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6240 : Solves middleDown 157464 149767 :=
  split n19683_6240 n19683_12801 n19683_19362

private theorem n2187_1866 : Solves middleDown 52488 44791 :=
  split n6561_1866 n6561_4053 n6561_6240

private theorem n729_408 : Solves middleDown 17496 9799 :=
  split n2187_408 n2187_1137 n2187_1866

private theorem n2187_651 : Solves middleDown 52488 15631 :=
  leaf [.E,.I,.U,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1380 : Solves middleDown 52488 33127 :=
  leaf [.E,.I,.U,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2109 : Solves middleDown 52488 50623 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_651 : Solves middleDown 17496 15631 :=
  split n2187_651 n2187_1380 n2187_2109

private theorem n243_165 : Solves middleDown 5832 3967 :=
  split n729_165 n729_408 n729_651

private theorem n81_3 : Solves middleDown 1944 79 :=
  split n243_3 n243_84 n243_165

private theorem n243_30 : Solves middleDown 5832 727 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_111 : Solves middleDown 5832 2671 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_192 : Solves middleDown 17496 4615 :=
  leaf [.E,.I,.U,.E,.I,.I,.E,.Z,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_435 : Solves middleDown 17496 10447 :=
  leaf [.E,.I,.U,.E,.I,.I,.E,.Z,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_678 : Solves middleDown 17496 16279 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_192 : Solves middleDown 5832 4615 :=
  split n729_192 n729_435 n729_678

private theorem n81_30 : Solves middleDown 1944 727 :=
  split n243_30 n243_111 n243_192

private theorem n243_57 : Solves middleDown 5832 1375 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_138 : Solves middleDown 5832 3319 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_219 : Solves middleDown 5832 5263 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_57 : Solves middleDown 1944 1375 :=
  split n243_57 n243_138 n243_219

private theorem n27_3 : Solves middleDown 648 79 :=
  split n81_3 n81_30 n81_57

private theorem n729_12 : Solves middleDown 17496 295 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_255 : Solves middleDown 52488 6127 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_984 : Solves middleDown 52488 23623 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1713 : Solves middleDown 52488 41119 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_255 : Solves middleDown 17496 6127 :=
  split n2187_255 n2187_984 n2187_1713

private theorem n729_498 : Solves middleDown 17496 11959 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_12 : Solves middleDown 5832 295 :=
  split n729_12 n729_255 n729_498

private theorem n243_93 : Solves middleDown 5832 2239 :=
  leaf [.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_174 : Solves middleDown 5832 4183 :=
  leaf [.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_12 : Solves middleDown 1944 295 :=
  split n243_12 n243_93 n243_174

private theorem n729_39 : Solves middleDown 17496 943 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_282 : Solves middleDown 17496 6775 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_525 : Solves middleDown 17496 12607 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_39 : Solves middleDown 5832 943 :=
  split n729_39 n729_282 n729_525

private theorem n729_120 : Solves middleDown 17496 2887 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_363 : Solves middleDown 17496 8719 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_606 : Solves middleDown 52488 14551 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1335 : Solves middleDown 52488 32047 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_2064 : Solves middleDown 52488 49543 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_606 : Solves middleDown 17496 14551 :=
  split n2187_606 n2187_1335 n2187_2064

private theorem n243_120 : Solves middleDown 5832 2887 :=
  split n729_120 n729_363 n729_606

private theorem n243_201 : Solves middleDown 5832 4831 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_39 : Solves middleDown 1944 943 :=
  split n243_39 n243_120 n243_201

private theorem n243_66 : Solves middleDown 5832 1591 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_147 : Solves middleDown 5832 3535 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_228 : Solves middleDown 5832 5479 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_66 : Solves middleDown 1944 1591 :=
  split n243_66 n243_147 n243_228

private theorem n27_12 : Solves middleDown 648 295 :=
  split n81_12 n81_39 n81_66

private theorem n243_21 : Solves middleDown 5832 511 :=
  leaf [.E,.I,.U,.E,.I,.Z,.H,.H] (by decide +kernel)

private theorem n729_102 : Solves middleDown 17496 2455 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_345 : Solves middleDown 17496 8287 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.U,.O,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_588 : Solves middleDown 17496 14119 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.U,.O,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_102 : Solves middleDown 5832 2455 :=
  split n729_102 n729_345 n729_588

private theorem n243_183 : Solves middleDown 5832 4399 :=
  leaf [.E,.I,.U,.E,.I,.Z,.H,.H] (by decide +kernel)

private theorem n81_21 : Solves middleDown 1944 511 :=
  split n243_21 n243_102 n243_183

private theorem n243_48 : Solves middleDown 5832 1159 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_129 : Solves middleDown 5832 3103 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_210 : Solves middleDown 52488 5047 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_939 : Solves middleDown 52488 22543 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1668 : Solves middleDown 52488 40039 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_210 : Solves middleDown 17496 5047 :=
  split n2187_210 n2187_939 n2187_1668

private theorem n729_453 : Solves middleDown 17496 10879 :=
  leaf [.E,.I,.U,.E,.I,.I,.E,.E,.Z,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_696 : Solves middleDown 17496 16711 :=
  leaf [.E,.I,.U,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_210 : Solves middleDown 5832 5047 :=
  split n729_210 n729_453 n729_696

private theorem n81_48 : Solves middleDown 1944 1159 :=
  split n243_48 n243_129 n243_210

private theorem n729_75 : Solves middleDown 17496 1807 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.I,.E,.I,.I] (by decide +kernel)

private theorem n729_318 : Solves middleDown 17496 7639 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_561 : Solves middleDown 17496 13471 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_75 : Solves middleDown 5832 1807 :=
  split n729_75 n729_318 n729_561

private theorem n2187_156 : Solves middleDown 52488 3751 :=
  leaf [.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_885 : Solves middleDown 52488 21247 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1614 : Solves middleDown 52488 38743 :=
  leaf [.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_156 : Solves middleDown 17496 3751 :=
  split n2187_156 n2187_885 n2187_1614

private theorem n729_399 : Solves middleDown 17496 9583 :=
  leaf [.E,.I,.U,.E,.I,.I,.Z,.H,.I] (by decide +kernel)

private theorem n729_642 : Solves middleDown 17496 15415 :=
  leaf [.E,.I,.U,.E,.I,.I,.Z,.H,.I] (by decide +kernel)

private theorem n243_156 : Solves middleDown 5832 3751 :=
  split n729_156 n729_399 n729_642

private theorem n243_237 : Solves middleDown 5832 5695 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n81_75 : Solves middleDown 1944 1807 :=
  split n243_75 n243_156 n243_237

private theorem n27_21 : Solves middleDown 648 511 :=
  split n81_21 n81_48 n81_75

private theorem n9_3 : Solves middleDown 216 79 :=
  split n27_3 n27_12 n27_21

private theorem n729_6 : Solves middleDown 17496 151 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.I] (by decide +kernel)

private theorem n729_249 : Solves middleDown 17496 5983 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.I] (by decide +kernel)

private theorem n729_492 : Solves middleDown 17496 11815 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_6 : Solves middleDown 5832 151 :=
  split n729_6 n729_249 n729_492

private theorem n2187_87 : Solves middleDown 52488 2095 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_816 : Solves middleDown 52488 19591 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.Z,.H,.I,.I] (by decide +kernel)

private theorem n2187_1545 : Solves middleDown 52488 37087 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_87 : Solves middleDown 17496 2095 :=
  split n2187_87 n2187_816 n2187_1545

private theorem n729_330 : Solves middleDown 17496 7927 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_573 : Solves middleDown 17496 13759 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_87 : Solves middleDown 5832 2095 :=
  split n729_87 n729_330 n729_573

private theorem n729_168 : Solves middleDown 17496 4039 :=
  leaf [.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_411 : Solves middleDown 17496 9871 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_654 : Solves middleDown 17496 15703 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_168 : Solves middleDown 5832 4039 :=
  split n729_168 n729_411 n729_654

private theorem n81_6 : Solves middleDown 1944 151 :=
  split n243_6 n243_87 n243_168

private theorem n243_33 : Solves middleDown 5832 799 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I,.I] (by decide +kernel)

private theorem n243_114 : Solves middleDown 5832 2743 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.Z,.H,.I,.I] (by decide +kernel)

private theorem n243_195 : Solves middleDown 5832 4687 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_33 : Solves middleDown 1944 799 :=
  split n243_33 n243_114 n243_195

private theorem n243_60 : Solves middleDown 5832 1447 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_141 : Solves middleDown 17496 3391 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n2187_384 : Solves middleDown 52488 9223 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1113 : Solves middleDown 52488 26719 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1842 : Solves middleDown 52488 44215 :=
  leaf [.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_384 : Solves middleDown 17496 9223 :=
  split n2187_384 n2187_1113 n2187_1842

private theorem n729_627 : Solves middleDown 17496 15055 :=
  leaf [.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.H,.O,.Z,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_141 : Solves middleDown 5832 3391 :=
  split n729_141 n729_384 n729_627

private theorem n243_222 : Solves middleDown 5832 5335 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_60 : Solves middleDown 1944 1447 :=
  split n243_60 n243_141 n243_222

private theorem n27_6 : Solves middleDown 648 151 :=
  split n81_6 n81_33 n81_60

private theorem n81_15 : Solves middleDown 1944 367 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.Z,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_42 : Solves middleDown 1944 1015 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_69 : Solves middleDown 1944 1663 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n27_15 : Solves middleDown 648 367 :=
  split n81_15 n81_42 n81_69

private theorem n243_24 : Solves middleDown 5832 583 :=
  leaf [.E,.E,.E,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.O,.Z,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_105 : Solves middleDown 5832 2527 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_186 : Solves middleDown 5832 4471 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_24 : Solves middleDown 1944 583 :=
  split n243_24 n243_105 n243_186

private theorem n81_51 : Solves middleDown 1944 1231 :=
  leaf [.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_78 : Solves middleDown 1944 1879 :=
  leaf [.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_24 : Solves middleDown 648 583 :=
  split n81_24 n81_51 n81_78

private theorem n9_6 : Solves middleDown 216 151 :=
  split n27_6 n27_15 n27_24

private theorem n3_0 : Solves middleDown 72 7 :=
  split n9_0 n9_3 n9_6

private theorem n3_1 : Solves middleDown 72 31 :=
  leaf [.E,.I,.I] (by decide +kernel)

private theorem n729_2 : Solves middleDown 17496 55 :=
  leaf [.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_245 : Solves middleDown 17496 5887 :=
  leaf [.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_488 : Solves middleDown 17496 11719 :=
  leaf [.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_2 : Solves middleDown 5832 55 :=
  split n729_2 n729_245 n729_488

private theorem n243_83 : Solves middleDown 5832 1999 :=
  leaf [.E,.E,.E,.Z,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_164 : Solves middleDown 5832 3943 :=
  leaf [.E,.E,.E,.Z,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_2 : Solves middleDown 1944 55 :=
  split n243_2 n243_83 n243_164

private theorem n243_29 : Solves middleDown 5832 703 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_110 : Solves middleDown 5832 2647 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_191 : Solves middleDown 5832 4591 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_29 : Solves middleDown 1944 703 :=
  split n243_29 n243_110 n243_191

private theorem n243_56 : Solves middleDown 5832 1351 :=
  leaf [.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_137 : Solves middleDown 5832 3295 :=
  leaf [.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_218 : Solves middleDown 5832 5239 :=
  leaf [.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_56 : Solves middleDown 1944 1351 :=
  split n243_56 n243_137 n243_218

private theorem n27_2 : Solves middleDown 648 55 :=
  split n81_2 n81_29 n81_56

private theorem n243_11 : Solves middleDown 5832 271 :=
  leaf [.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_92 : Solves middleDown 17496 2215 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_335 : Solves middleDown 17496 8047 :=
  leaf [.O,.E,.E,.Z,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_578 : Solves middleDown 17496 13879 :=
  leaf [.O,.E,.E,.Z,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_92 : Solves middleDown 5832 2215 :=
  split n729_92 n729_335 n729_578

private theorem n243_173 : Solves middleDown 5832 4159 :=
  leaf [.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_11 : Solves middleDown 1944 271 :=
  split n243_11 n243_92 n243_173

private theorem n81_38 : Solves middleDown 1944 919 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_65 : Solves middleDown 1944 1567 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_11 : Solves middleDown 648 271 :=
  split n81_11 n81_38 n81_65

private theorem n243_20 : Solves middleDown 5832 487 :=
  leaf [.E,.I,.E,.I,.E,.E,.E,.Z,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_101 : Solves middleDown 5832 2431 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_182 : Solves middleDown 17496 4375 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_425 : Solves middleDown 17496 10207 :=
  leaf [.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_668 : Solves middleDown 17496 16039 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_182 : Solves middleDown 5832 4375 :=
  split n729_182 n729_425 n729_668

private theorem n81_20 : Solves middleDown 1944 487 :=
  split n243_20 n243_101 n243_182

private theorem n243_47 : Solves middleDown 5832 1135 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_128 : Solves middleDown 5832 3079 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_209 : Solves middleDown 5832 5023 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_47 : Solves middleDown 1944 1135 :=
  split n243_47 n243_128 n243_209

private theorem n243_74 : Solves middleDown 5832 1783 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_155 : Solves middleDown 5832 3727 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_236 : Solves middleDown 17496 5671 :=
  leaf [.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n729_479 : Solves middleDown 17496 11503 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_722 : Solves middleDown 17496 17335 :=
  leaf [.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n243_236 : Solves middleDown 5832 5671 :=
  split n729_236 n729_479 n729_722

private theorem n81_74 : Solves middleDown 1944 1783 :=
  split n243_74 n243_155 n243_236

private theorem n27_20 : Solves middleDown 648 487 :=
  split n81_20 n81_47 n81_74

private theorem n9_2 : Solves middleDown 216 55 :=
  split n27_2 n27_11 n27_20

private theorem n27_5 : Solves middleDown 648 127 :=
  leaf [.O,.E,.E,.Z,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n27_14 : Solves middleDown 648 343 :=
  leaf [.O,.E,.E,.Z,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_23 : Solves middleDown 5832 559 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.Z,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_104 : Solves middleDown 5832 2503 :=
  leaf [.O,.E,.E,.Z,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_185 : Solves middleDown 17496 4447 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_428 : Solves middleDown 17496 10279 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H] (by decide +kernel)

private theorem n729_671 : Solves middleDown 17496 16111 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_185 : Solves middleDown 5832 4447 :=
  split n729_185 n729_428 n729_671

private theorem n81_23 : Solves middleDown 1944 559 :=
  split n243_23 n243_104 n243_185

private theorem n243_50 : Solves middleDown 5832 1207 :=
  leaf [.O,.E,.E,.Z,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_131 : Solves middleDown 5832 3151 :=
  leaf [.O,.E,.E,.Z,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_212 : Solves middleDown 17496 5095 :=
  leaf [.O,.E,.E,.Z,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_455 : Solves middleDown 17496 10927 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_698 : Solves middleDown 17496 16759 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_212 : Solves middleDown 5832 5095 :=
  split n729_212 n729_455 n729_698

private theorem n81_50 : Solves middleDown 1944 1207 :=
  split n243_50 n243_131 n243_212

private theorem n729_77 : Solves middleDown 17496 1855 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_320 : Solves middleDown 17496 7687 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_563 : Solves middleDown 17496 13519 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_77 : Solves middleDown 5832 1855 :=
  split n729_77 n729_320 n729_563

private theorem n729_158 : Solves middleDown 17496 3799 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.Z,.H,.H] (by decide +kernel)

private theorem n729_401 : Solves middleDown 17496 9631 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.Z,.H,.H] (by decide +kernel)

private theorem n729_644 : Solves middleDown 17496 15463 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.Z,.H,.H] (by decide +kernel)

private theorem n243_158 : Solves middleDown 5832 3799 :=
  split n729_158 n729_401 n729_644

private theorem n729_239 : Solves middleDown 17496 5743 :=
  leaf [.O,.E,.E,.Z,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_482 : Solves middleDown 17496 11575 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.Z,.H,.H] (by decide +kernel)

private theorem n729_725 : Solves middleDown 17496 17407 :=
  leaf [.O,.E,.E,.Z,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_239 : Solves middleDown 5832 5743 :=
  split n729_239 n729_482 n729_725

private theorem n81_77 : Solves middleDown 1944 1855 :=
  split n243_77 n243_158 n243_239

private theorem n27_23 : Solves middleDown 648 559 :=
  split n81_23 n81_50 n81_77

private theorem n9_5 : Solves middleDown 216 127 :=
  split n27_5 n27_14 n27_23

private theorem n81_8 : Solves middleDown 1944 199 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_35 : Solves middleDown 1944 847 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_62 : Solves middleDown 5832 1495 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_143 : Solves middleDown 5832 3439 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_224 : Solves middleDown 5832 5383 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_62 : Solves middleDown 1944 1495 :=
  split n243_62 n243_143 n243_224

private theorem n27_8 : Solves middleDown 648 199 :=
  split n81_8 n81_35 n81_62

private theorem n27_17 : Solves middleDown 648 415 :=
  leaf [.E,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n81_26 : Solves middleDown 1944 631 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_53 : Solves middleDown 1944 1279 :=
  leaf [.E,.I,.E,.Z,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_80 : Solves middleDown 1944 1927 :=
  leaf [.E,.I,.E,.Z,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n27_26 : Solves middleDown 648 631 :=
  split n81_26 n81_53 n81_80

private theorem n9_8 : Solves middleDown 216 199 :=
  split n27_8 n27_17 n27_26

private theorem n3_2 : Solves middleDown 72 55 :=
  split n9_2 n9_5 n9_8

theorem solved : Solves middleDown 24 7 :=
  split n3_0 n3_1 n3_2

#print axioms solved
end MiddleDown7

namespace MiddleDown15

private theorem n3_0 : Solves middleDown 72 15 :=
  leaf [.O,.O,.Z,.H,.I] (by decide +kernel)

private theorem n3_1 : Solves middleDown 72 39 :=
  leaf [.O,.O,.Z,.H,.I] (by decide +kernel)

private theorem n243_2 : Solves middleDown 5832 63 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_83 : Solves middleDown 5832 2007 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_164 : Solves middleDown 5832 3951 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_2 : Solves middleDown 1944 63 :=
  split n243_2 n243_83 n243_164

private theorem n243_29 : Solves middleDown 5832 711 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n243_110 : Solves middleDown 5832 2655 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H] (by decide +kernel)

private theorem n243_191 : Solves middleDown 5832 4599 :=
  leaf [.U,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_29 : Solves middleDown 1944 711 :=
  split n243_29 n243_110 n243_191

private theorem n729_56 : Solves middleDown 17496 1359 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_299 : Solves middleDown 17496 7191 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_542 : Solves middleDown 17496 13023 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_56 : Solves middleDown 5832 1359 :=
  split n729_56 n729_299 n729_542

private theorem n2187_137 : Solves middleDown 52488 3303 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_866 : Solves middleDown 52488 20799 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1595 : Solves middleDown 157464 38295 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_3782 : Solves middleDown 157464 90783 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I] (by decide +kernel)

private theorem n6561_5969 : Solves middleDown 157464 143271 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1595 : Solves middleDown 52488 38295 :=
  split n6561_1595 n6561_3782 n6561_5969

private theorem n729_137 : Solves middleDown 17496 3303 :=
  split n2187_137 n2187_866 n2187_1595

private theorem n2187_380 : Solves middleDown 52488 9135 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.I,.I] (by decide +kernel)

private theorem n2187_1109 : Solves middleDown 52488 26631 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.I,.I] (by decide +kernel)

private theorem n2187_1838 : Solves middleDown 52488 44127 :=
  leaf [.U,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_380 : Solves middleDown 17496 9135 :=
  split n2187_380 n2187_1109 n2187_1838

private theorem n729_623 : Solves middleDown 17496 14967 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_137 : Solves middleDown 5832 3303 :=
  split n729_137 n729_380 n729_623

private theorem n729_218 : Solves middleDown 17496 5247 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_461 : Solves middleDown 17496 11079 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_704 : Solves middleDown 52488 16911 :=
  leaf [.U,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1433 : Solves middleDown 52488 34407 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_2162 : Solves middleDown 52488 51903 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_704 : Solves middleDown 17496 16911 :=
  split n2187_704 n2187_1433 n2187_2162

private theorem n243_218 : Solves middleDown 5832 5247 :=
  split n729_218 n729_461 n729_704

private theorem n81_56 : Solves middleDown 1944 1359 :=
  split n243_56 n243_137 n243_218

private theorem n27_2 : Solves middleDown 648 63 :=
  split n81_2 n81_29 n81_56

private theorem n243_11 : Solves middleDown 5832 279 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_92 : Solves middleDown 5832 2223 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_173 : Solves middleDown 17496 4167 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_416 : Solves middleDown 17496 9999 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_659 : Solves middleDown 17496 15831 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_173 : Solves middleDown 5832 4167 :=
  split n729_173 n729_416 n729_659

private theorem n81_11 : Solves middleDown 1944 279 :=
  split n243_11 n243_92 n243_173

private theorem n729_38 : Solves middleDown 17496 927 :=
  leaf [.U,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_281 : Solves middleDown 17496 6759 :=
  leaf [.U,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_524 : Solves middleDown 17496 12591 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_38 : Solves middleDown 5832 927 :=
  split n729_38 n729_281 n729_524

private theorem n2187_119 : Solves middleDown 52488 2871 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_848 : Solves middleDown 52488 20367 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1577 : Solves middleDown 52488 37863 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_119 : Solves middleDown 17496 2871 :=
  split n2187_119 n2187_848 n2187_1577

private theorem n2187_362 : Solves middleDown 52488 8703 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1091 : Solves middleDown 52488 26199 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_1820 : Solves middleDown 157464 43695 :=
  leaf [.U,.E,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_4007 : Solves middleDown 157464 96183 :=
  leaf [.U,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n6561_6194 : Solves middleDown 157464 148671 :=
  leaf [.U,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n2187_1820 : Solves middleDown 52488 43695 :=
  split n6561_1820 n6561_4007 n6561_6194

private theorem n729_362 : Solves middleDown 17496 8703 :=
  split n2187_362 n2187_1091 n2187_1820

private theorem n2187_605 : Solves middleDown 52488 14535 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1334 : Solves middleDown 52488 32031 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_2063 : Solves middleDown 52488 49527 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_605 : Solves middleDown 17496 14535 :=
  split n2187_605 n2187_1334 n2187_2063

private theorem n243_119 : Solves middleDown 5832 2871 :=
  split n729_119 n729_362 n729_605

private theorem n729_200 : Solves middleDown 17496 4815 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_443 : Solves middleDown 17496 10647 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_686 : Solves middleDown 17496 16479 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_200 : Solves middleDown 5832 4815 :=
  split n729_200 n729_443 n729_686

private theorem n81_38 : Solves middleDown 1944 927 :=
  split n243_38 n243_119 n243_200

private theorem n729_65 : Solves middleDown 17496 1575 :=
  leaf [.U,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_308 : Solves middleDown 17496 7407 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_551 : Solves middleDown 17496 13239 :=
  leaf [.U,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_65 : Solves middleDown 5832 1575 :=
  split n729_65 n729_308 n729_551

private theorem n729_146 : Solves middleDown 17496 3519 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n2187_389 : Solves middleDown 52488 9351 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1118 : Solves middleDown 52488 26847 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1847 : Solves middleDown 52488 44343 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_389 : Solves middleDown 17496 9351 :=
  split n2187_389 n2187_1118 n2187_1847

private theorem n729_632 : Solves middleDown 17496 15183 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n243_146 : Solves middleDown 5832 3519 :=
  split n729_146 n729_389 n729_632

private theorem n6561_227 : Solves middleDown 157464 5463 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.I,.I] (by decide +kernel)

private theorem n6561_2414 : Solves middleDown 157464 57951 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.I] (by decide +kernel)

private theorem n6561_4601 : Solves middleDown 157464 110439 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.I,.I] (by decide +kernel)

private theorem n2187_227 : Solves middleDown 52488 5463 :=
  split n6561_227 n6561_2414 n6561_4601

private theorem n6561_956 : Solves middleDown 157464 22959 :=
  leaf [.U,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_3143 : Solves middleDown 157464 75447 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5330 : Solves middleDown 157464 127935 :=
  leaf [.U,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_956 : Solves middleDown 52488 22959 :=
  split n6561_956 n6561_3143 n6561_5330

private theorem n6561_1685 : Solves middleDown 157464 40455 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3872 : Solves middleDown 157464 92943 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6059 : Solves middleDown 157464 145431 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1685 : Solves middleDown 52488 40455 :=
  split n6561_1685 n6561_3872 n6561_6059

private theorem n729_227 : Solves middleDown 17496 5463 :=
  split n2187_227 n2187_956 n2187_1685

private theorem n2187_470 : Solves middleDown 52488 11295 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1199 : Solves middleDown 52488 28791 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1928 : Solves middleDown 52488 46287 :=
  leaf [.U,.O,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_470 : Solves middleDown 17496 11295 :=
  split n2187_470 n2187_1199 n2187_1928

private theorem n2187_713 : Solves middleDown 52488 17127 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1442 : Solves middleDown 52488 34623 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_2171 : Solves middleDown 52488 52119 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_713 : Solves middleDown 17496 17127 :=
  split n2187_713 n2187_1442 n2187_2171

private theorem n243_227 : Solves middleDown 5832 5463 :=
  split n729_227 n729_470 n729_713

private theorem n81_65 : Solves middleDown 1944 1575 :=
  split n243_65 n243_146 n243_227

private theorem n27_11 : Solves middleDown 648 279 :=
  split n81_11 n81_38 n81_65

private theorem n729_20 : Solves middleDown 17496 495 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_263 : Solves middleDown 52488 6327 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.Z,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n2187_992 : Solves middleDown 52488 23823 :=
  leaf [.U,.E,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1721 : Solves middleDown 52488 41319 :=
  leaf [.U,.E,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_263 : Solves middleDown 17496 6327 :=
  split n2187_263 n2187_992 n2187_1721

private theorem n729_506 : Solves middleDown 17496 12159 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_20 : Solves middleDown 5832 495 :=
  split n729_20 n729_263 n729_506

private theorem n729_101 : Solves middleDown 17496 2439 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I] (by decide +kernel)

private theorem n729_344 : Solves middleDown 17496 8271 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.Z,.H,.I,.I] (by decide +kernel)

private theorem n729_587 : Solves middleDown 17496 14103 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_101 : Solves middleDown 5832 2439 :=
  split n729_101 n729_344 n729_587

private theorem n729_182 : Solves middleDown 17496 4383 :=
  leaf [.U,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_425 : Solves middleDown 52488 10215 :=
  leaf [.U,.O,.E,.E,.Z,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_1154 : Solves middleDown 52488 27711 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_1883 : Solves middleDown 52488 45207 :=
  leaf [.U,.O,.E,.E,.Z,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n729_425 : Solves middleDown 17496 10215 :=
  split n2187_425 n2187_1154 n2187_1883

private theorem n729_668 : Solves middleDown 17496 16047 :=
  leaf [.U,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_182 : Solves middleDown 5832 4383 :=
  split n729_182 n729_425 n729_668

private theorem n81_20 : Solves middleDown 1944 495 :=
  split n243_20 n243_101 n243_182

private theorem n729_47 : Solves middleDown 17496 1143 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_290 : Solves middleDown 17496 6975 :=
  leaf [.U,.O,.E,.E,.Z,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n729_533 : Solves middleDown 17496 12807 :=
  leaf [.U,.O,.E,.E,.Z,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n243_47 : Solves middleDown 5832 1143 :=
  split n729_47 n729_290 n729_533

private theorem n729_128 : Solves middleDown 17496 3087 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_371 : Solves middleDown 17496 8919 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_614 : Solves middleDown 52488 14751 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1343 : Solves middleDown 52488 32247 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2072 : Solves middleDown 52488 49743 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_614 : Solves middleDown 17496 14751 :=
  split n2187_614 n2187_1343 n2187_2072

private theorem n243_128 : Solves middleDown 5832 3087 :=
  split n729_128 n729_371 n729_614

private theorem n2187_209 : Solves middleDown 52488 5031 :=
  leaf [.U,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n2187_938 : Solves middleDown 52488 22527 :=
  leaf [.U,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n2187_1667 : Solves middleDown 52488 40023 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_209 : Solves middleDown 17496 5031 :=
  split n2187_209 n2187_938 n2187_1667

private theorem n729_452 : Solves middleDown 17496 10863 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_695 : Solves middleDown 17496 16695 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_209 : Solves middleDown 5832 5031 :=
  split n729_209 n729_452 n729_695

private theorem n81_47 : Solves middleDown 1944 1143 :=
  split n243_47 n243_128 n243_209

private theorem n243_74 : Solves middleDown 5832 1791 :=
  leaf [.U,.O,.E,.E,.Z,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n243_155 : Solves middleDown 5832 3735 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_236 : Solves middleDown 5832 5679 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_74 : Solves middleDown 1944 1791 :=
  split n243_74 n243_155 n243_236

private theorem n27_20 : Solves middleDown 648 495 :=
  split n81_20 n81_47 n81_74

private theorem n9_2 : Solves middleDown 216 63 :=
  split n27_2 n27_11 n27_20

private theorem n243_5 : Solves middleDown 5832 135 :=
  leaf [.U,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_86 : Solves middleDown 5832 2079 :=
  leaf [.U,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_167 : Solves middleDown 17496 4023 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_410 : Solves middleDown 17496 9855 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_653 : Solves middleDown 17496 15687 :=
  leaf [.U,.O,.E,.E,.Z,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_167 : Solves middleDown 5832 4023 :=
  split n729_167 n729_410 n729_653

private theorem n81_5 : Solves middleDown 1944 135 :=
  split n243_5 n243_86 n243_167

private theorem n243_32 : Solves middleDown 5832 783 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.Z,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_113 : Solves middleDown 17496 2727 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_356 : Solves middleDown 17496 8559 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_599 : Solves middleDown 17496 14391 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_113 : Solves middleDown 5832 2727 :=
  split n729_113 n729_356 n729_599

private theorem n729_194 : Solves middleDown 17496 4671 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_437 : Solves middleDown 17496 10503 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_680 : Solves middleDown 17496 16335 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_194 : Solves middleDown 5832 4671 :=
  split n729_194 n729_437 n729_680

private theorem n81_32 : Solves middleDown 1944 783 :=
  split n243_32 n243_113 n243_194

private theorem n81_59 : Solves middleDown 1944 1431 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n27_5 : Solves middleDown 648 135 :=
  split n81_5 n81_32 n81_59

private theorem n243_14 : Solves middleDown 5832 351 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_95 : Solves middleDown 5832 2295 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_176 : Solves middleDown 5832 4239 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_14 : Solves middleDown 1944 351 :=
  split n243_14 n243_95 n243_176

private theorem n729_41 : Solves middleDown 17496 999 :=
  leaf [.U,.E,.E,.E,.Z,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n2187_284 : Solves middleDown 52488 6831 :=
  leaf [.U,.O,.E,.E,.Z,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1013 : Solves middleDown 52488 24327 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1742 : Solves middleDown 52488 41823 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_284 : Solves middleDown 17496 6831 :=
  split n2187_284 n2187_1013 n2187_1742

private theorem n729_527 : Solves middleDown 17496 12663 :=
  leaf [.U,.E,.E,.E,.Z,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_41 : Solves middleDown 5832 999 :=
  split n729_41 n729_284 n729_527

private theorem n729_122 : Solves middleDown 17496 2943 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_365 : Solves middleDown 17496 8775 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_608 : Solves middleDown 17496 14607 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_122 : Solves middleDown 5832 2943 :=
  split n729_122 n729_365 n729_608

private theorem n729_203 : Solves middleDown 17496 4887 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_446 : Solves middleDown 17496 10719 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_689 : Solves middleDown 17496 16551 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_203 : Solves middleDown 5832 4887 :=
  split n729_203 n729_446 n729_689

private theorem n81_41 : Solves middleDown 1944 999 :=
  split n243_41 n243_122 n243_203

private theorem n243_68 : Solves middleDown 5832 1647 :=
  leaf [.U,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_149 : Solves middleDown 52488 3591 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_878 : Solves middleDown 52488 21087 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1607 : Solves middleDown 52488 38583 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_149 : Solves middleDown 17496 3591 :=
  split n2187_149 n2187_878 n2187_1607

private theorem n729_392 : Solves middleDown 17496 9423 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_635 : Solves middleDown 17496 15255 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_149 : Solves middleDown 5832 3591 :=
  split n729_149 n729_392 n729_635

private theorem n243_230 : Solves middleDown 5832 5535 :=
  leaf [.U,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I] (by decide +kernel)

private theorem n81_68 : Solves middleDown 1944 1647 :=
  split n243_68 n243_149 n243_230

private theorem n27_14 : Solves middleDown 648 351 :=
  split n81_14 n81_41 n81_68

private theorem n729_23 : Solves middleDown 17496 567 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_266 : Solves middleDown 52488 6399 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.I,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_995 : Solves middleDown 52488 23895 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.I,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1724 : Solves middleDown 52488 41391 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.O,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_266 : Solves middleDown 17496 6399 :=
  split n2187_266 n2187_995 n2187_1724

private theorem n729_509 : Solves middleDown 17496 12231 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_23 : Solves middleDown 5832 567 :=
  split n729_23 n729_266 n729_509

private theorem n729_104 : Solves middleDown 17496 2511 :=
  leaf [.U,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_347 : Solves middleDown 17496 8343 :=
  leaf [.U,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_590 : Solves middleDown 52488 14175 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1319 : Solves middleDown 52488 31671 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_2048 : Solves middleDown 52488 49167 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.I,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_590 : Solves middleDown 17496 14175 :=
  split n2187_590 n2187_1319 n2187_2048

private theorem n243_104 : Solves middleDown 5832 2511 :=
  split n729_104 n729_347 n729_590

private theorem n729_185 : Solves middleDown 17496 4455 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_428 : Solves middleDown 17496 10287 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_671 : Solves middleDown 17496 16119 :=
  leaf [.U,.O,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_185 : Solves middleDown 5832 4455 :=
  split n729_185 n729_428 n729_671

private theorem n81_23 : Solves middleDown 1944 567 :=
  split n243_23 n243_104 n243_185

private theorem n729_50 : Solves middleDown 17496 1215 :=
  leaf [.U,.E,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_293 : Solves middleDown 17496 7047 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n729_536 : Solves middleDown 17496 12879 :=
  leaf [.U,.E,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_50 : Solves middleDown 5832 1215 :=
  split n729_50 n729_293 n729_536

private theorem n243_131 : Solves middleDown 5832 3159 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_212 : Solves middleDown 5832 5103 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_50 : Solves middleDown 1944 1215 :=
  split n243_50 n243_131 n243_212

private theorem n243_77 : Solves middleDown 5832 1863 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_158 : Solves middleDown 5832 3807 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_239 : Solves middleDown 17496 5751 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n729_482 : Solves middleDown 17496 11583 :=
  leaf [.U,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_725 : Solves middleDown 17496 17415 :=
  leaf [.U,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_239 : Solves middleDown 5832 5751 :=
  split n729_239 n729_482 n729_725

private theorem n81_77 : Solves middleDown 1944 1863 :=
  split n243_77 n243_158 n243_239

private theorem n27_23 : Solves middleDown 648 567 :=
  split n81_23 n81_50 n81_77

private theorem n9_5 : Solves middleDown 216 135 :=
  split n27_5 n27_14 n27_23

private theorem n243_8 : Solves middleDown 5832 207 :=
  leaf [.U,.E,.I,.E,.I,.Z,.H,.H] (by decide +kernel)

private theorem n243_89 : Solves middleDown 5832 2151 :=
  leaf [.U,.E,.I,.E,.I,.Z,.H,.H] (by decide +kernel)

private theorem n243_170 : Solves middleDown 5832 4095 :=
  leaf [.O,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_8 : Solves middleDown 1944 207 :=
  split n243_8 n243_89 n243_170

private theorem n729_35 : Solves middleDown 17496 855 :=
  leaf [.U,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_278 : Solves middleDown 17496 6687 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_521 : Solves middleDown 17496 12519 :=
  leaf [.U,.E,.I,.E,.I,.I,.E,.E,.Z,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_35 : Solves middleDown 5832 855 :=
  split n729_35 n729_278 n729_521

private theorem n729_116 : Solves middleDown 17496 2799 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_359 : Solves middleDown 17496 8631 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_602 : Solves middleDown 17496 14463 :=
  leaf [.U,.E,.I,.E,.I,.I,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n243_116 : Solves middleDown 5832 2799 :=
  split n729_116 n729_359 n729_602

private theorem n729_197 : Solves middleDown 17496 4743 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_440 : Solves middleDown 17496 10575 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_683 : Solves middleDown 52488 16407 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1412 : Solves middleDown 52488 33903 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2141 : Solves middleDown 52488 51399 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_683 : Solves middleDown 17496 16407 :=
  split n2187_683 n2187_1412 n2187_2141

private theorem n243_197 : Solves middleDown 5832 4743 :=
  split n729_197 n729_440 n729_683

private theorem n81_35 : Solves middleDown 1944 855 :=
  split n243_35 n243_116 n243_197

private theorem n243_62 : Solves middleDown 5832 1503 :=
  leaf [.U,.E,.I,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_143 : Solves middleDown 17496 3447 :=
  leaf [.U,.E,.I,.E,.I,.I,.I,.I,.E,.I,.I] (by decide +kernel)

private theorem n2187_386 : Solves middleDown 52488 9279 :=
  leaf [.U,.E,.I,.E,.I,.I,.I,.E,.E,.Z,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1115 : Solves middleDown 52488 26775 :=
  leaf [.U,.E,.I,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1844 : Solves middleDown 157464 44271 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_4031 : Solves middleDown 157464 96759 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6218 : Solves middleDown 157464 149247 :=
  leaf [.U,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n2187_1844 : Solves middleDown 52488 44271 :=
  split n6561_1844 n6561_4031 n6561_6218

private theorem n729_386 : Solves middleDown 17496 9279 :=
  split n2187_386 n2187_1115 n2187_1844

private theorem n2187_629 : Solves middleDown 52488 15111 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1358 : Solves middleDown 52488 32607 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_2087 : Solves middleDown 52488 50103 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_629 : Solves middleDown 17496 15111 :=
  split n2187_629 n2187_1358 n2187_2087

private theorem n243_143 : Solves middleDown 5832 3447 :=
  split n729_143 n729_386 n729_629

private theorem n729_224 : Solves middleDown 17496 5391 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_467 : Solves middleDown 17496 11223 :=
  leaf [.U,.E,.I,.E,.I,.I,.Z,.H,.I] (by decide +kernel)

private theorem n729_710 : Solves middleDown 17496 17055 :=
  leaf [.U,.E,.I,.E,.I,.I,.Z,.H,.I] (by decide +kernel)

private theorem n243_224 : Solves middleDown 5832 5391 :=
  split n729_224 n729_467 n729_710

private theorem n81_62 : Solves middleDown 1944 1503 :=
  split n243_62 n243_143 n243_224

private theorem n27_8 : Solves middleDown 648 207 :=
  split n81_8 n81_35 n81_62

private theorem n81_17 : Solves middleDown 1944 423 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_44 : Solves middleDown 1944 1071 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_71 : Solves middleDown 5832 1719 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_152 : Solves middleDown 5832 3663 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_233 : Solves middleDown 5832 5607 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_71 : Solves middleDown 1944 1719 :=
  split n243_71 n243_152 n243_233

private theorem n27_17 : Solves middleDown 648 423 :=
  split n81_17 n81_44 n81_71

private theorem n729_26 : Solves middleDown 17496 639 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_269 : Solves middleDown 17496 6471 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_512 : Solves middleDown 52488 12303 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_1241 : Solves middleDown 157464 29799 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_3428 : Solves middleDown 157464 82287 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n19683_5615 : Solves middleDown 472392 134775 :=
  leaf [.O,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n19683_12176 : Solves middleDown 472392 292239 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n19683_18737 : Solves middleDown 472392 449703 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_5615 : Solves middleDown 157464 134775 :=
  split n19683_5615 n19683_12176 n19683_18737

private theorem n2187_1241 : Solves middleDown 52488 29799 :=
  split n6561_1241 n6561_3428 n6561_5615

private theorem n2187_1970 : Solves middleDown 52488 47295 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_512 : Solves middleDown 17496 12303 :=
  split n2187_512 n2187_1241 n2187_1970

private theorem n243_26 : Solves middleDown 5832 639 :=
  split n729_26 n729_269 n729_512

private theorem n729_107 : Solves middleDown 17496 2583 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_350 : Solves middleDown 17496 8415 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_593 : Solves middleDown 17496 14247 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_107 : Solves middleDown 5832 2583 :=
  split n729_107 n729_350 n729_593

private theorem n2187_188 : Solves middleDown 52488 4527 :=
  leaf [.U,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.O,.Z,.H,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_917 : Solves middleDown 157464 22023 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n6561_3104 : Solves middleDown 157464 74511 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n6561_5291 : Solves middleDown 157464 126999 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_917 : Solves middleDown 52488 22023 :=
  split n6561_917 n6561_3104 n6561_5291

private theorem n2187_1646 : Solves middleDown 52488 39519 :=
  leaf [.U,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_188 : Solves middleDown 17496 4527 :=
  split n2187_188 n2187_917 n2187_1646

private theorem n2187_431 : Solves middleDown 52488 10359 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1160 : Solves middleDown 52488 27855 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1889 : Solves middleDown 52488 45351 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_431 : Solves middleDown 17496 10359 :=
  split n2187_431 n2187_1160 n2187_1889

private theorem n2187_674 : Solves middleDown 52488 16191 :=
  leaf [.U,.E,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.I,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1403 : Solves middleDown 52488 33687 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_2132 : Solves middleDown 52488 51183 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_674 : Solves middleDown 17496 16191 :=
  split n2187_674 n2187_1403 n2187_2132

private theorem n243_188 : Solves middleDown 5832 4527 :=
  split n729_188 n729_431 n729_674

private theorem n81_26 : Solves middleDown 1944 639 :=
  split n243_26 n243_107 n243_188

private theorem n243_53 : Solves middleDown 5832 1287 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_134 : Solves middleDown 5832 3231 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_215 : Solves middleDown 5832 5175 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_53 : Solves middleDown 1944 1287 :=
  split n243_53 n243_134 n243_215

private theorem n243_80 : Solves middleDown 5832 1935 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_161 : Solves middleDown 17496 3879 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_404 : Solves middleDown 17496 9711 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_647 : Solves middleDown 17496 15543 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.Z,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_161 : Solves middleDown 5832 3879 :=
  split n729_161 n729_404 n729_647

private theorem n243_242 : Solves middleDown 5832 5823 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.H,.H,.O,.Z,.H,.I,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.Z,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.I,.I,.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_80 : Solves middleDown 1944 1935 :=
  split n243_80 n243_161 n243_242

private theorem n27_26 : Solves middleDown 648 639 :=
  split n81_26 n81_53 n81_80

private theorem n9_8 : Solves middleDown 216 207 :=
  split n27_8 n27_17 n27_26

private theorem n3_2 : Solves middleDown 72 63 :=
  split n9_2 n9_5 n9_8

theorem solved : Solves middleDown 24 15 :=
  split n3_0 n3_1 n3_2

#print axioms solved
end MiddleDown15

namespace MiddleDown27

private theorem n9_0 : Solves middleDown 864 27 :=
  leaf [.O,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n9_3 : Solves middleDown 864 315 :=
  leaf [.O,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_6 : Solves middleDown 7776 603 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_33 : Solves middleDown 7776 3195 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_60 : Solves middleDown 7776 5787 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_6 : Solves middleDown 2592 603 :=
  split n81_6 n81_33 n81_60

private theorem n27_15 : Solves middleDown 2592 1467 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_24 : Solves middleDown 2592 2331 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n9_6 : Solves middleDown 864 603 :=
  split n27_6 n27_15 n27_24

private theorem n3_0 : Solves middleDown 288 27 :=
  split n9_0 n9_3 n9_6

private theorem n3_1 : Solves middleDown 288 123 :=
  leaf [.O,.O,.Z,.O,.H,.H] (by decide +kernel)

private theorem n3_2 : Solves middleDown 288 219 :=
  leaf [.O,.O,.Z,.O,.H,.H] (by decide +kernel)

theorem solved : Solves middleDown 96 27 :=
  split n3_0 n3_1 n3_2

#print axioms solved
end MiddleDown27

namespace MiddleDown91

private theorem n27_0 : Solves middleDown 2592 91 :=
  leaf [.E,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n81_9 : Solves middleDown 7776 955 :=
  leaf [.E,.I,.E,.Z,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_36 : Solves middleDown 7776 3547 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_63 : Solves middleDown 7776 6139 :=
  leaf [.E,.I,.E,.Z,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n27_9 : Solves middleDown 2592 955 :=
  split n81_9 n81_36 n81_63

private theorem n27_18 : Solves middleDown 2592 1819 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n9_0 : Solves middleDown 864 91 :=
  split n27_0 n27_9 n27_18

private theorem n9_3 : Solves middleDown 864 379 :=
  leaf [.O,.E,.E,.Z,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n9_6 : Solves middleDown 864 667 :=
  leaf [.O,.E,.E,.Z,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n3_0 : Solves middleDown 288 91 :=
  split n9_0 n9_3 n9_6

private theorem n27_1 : Solves middleDown 2592 187 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_10 : Solves middleDown 7776 1051 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_37 : Solves middleDown 7776 3643 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_64 : Solves middleDown 7776 6235 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.Z,.H,.I,.I,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_10 : Solves middleDown 2592 1051 :=
  split n81_10 n81_37 n81_64

private theorem n27_19 : Solves middleDown 2592 1915 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.H,.I,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.Z,.O,.O,.O,.H,.H,.I,.E,.Z,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n9_1 : Solves middleDown 864 187 :=
  split n27_1 n27_10 n27_19

private theorem n243_4 : Solves middleDown 23328 475 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_85 : Solves middleDown 23328 8251 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_166 : Solves middleDown 23328 16027 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_4 : Solves middleDown 7776 475 :=
  split n243_4 n243_85 n243_166

private theorem n243_31 : Solves middleDown 23328 3067 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.Z,.O,.E,.E,.I,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_112 : Solves middleDown 23328 10843 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_193 : Solves middleDown 23328 18619 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.Z,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_31 : Solves middleDown 7776 3067 :=
  split n243_31 n243_112 n243_193

private theorem n81_58 : Solves middleDown 7776 5659 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.Z,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.Z,.O,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.Z,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.I,.Z,.H,.O,.O,.H,.H,.I,.E,.I,.Z,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_4 : Solves middleDown 2592 475 :=
  split n81_4 n81_31 n81_58

private theorem n81_13 : Solves middleDown 7776 1339 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_40 : Solves middleDown 7776 3931 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_67 : Solves middleDown 7776 6523 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_13 : Solves middleDown 2592 1339 :=
  split n81_13 n81_40 n81_67

private theorem n81_22 : Solves middleDown 7776 2203 :=
  leaf [.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_49 : Solves middleDown 7776 4795 :=
  leaf [.E,.E,.E,.I,.E,.Z,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_76 : Solves middleDown 7776 7387 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.Z,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n27_22 : Solves middleDown 2592 2203 :=
  split n81_22 n81_49 n81_76

private theorem n9_4 : Solves middleDown 864 475 :=
  split n27_4 n27_13 n27_22

private theorem n27_7 : Solves middleDown 2592 763 :=
  leaf [.E,.E,.E,.E,.E,.Z,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.Z,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n27_16 : Solves middleDown 2592 1627 :=
  leaf [.E,.I,.U,.O,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_25 : Solves middleDown 2592 2491 :=
  leaf [.E,.I,.U,.O,.E,.E,.Z,.O,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n9_7 : Solves middleDown 864 763 :=
  split n27_7 n27_16 n27_25

private theorem n3_1 : Solves middleDown 288 187 :=
  split n9_1 n9_4 n9_7

private theorem n3_2 : Solves middleDown 288 283 :=
  leaf [.E,.I,.I] (by decide +kernel)

theorem solved : Solves middleDown 96 91 :=
  split n3_0 n3_1 n3_2

#print axioms solved
end MiddleDown91

end CollatzConjecture.PowerAdjacentWalk
