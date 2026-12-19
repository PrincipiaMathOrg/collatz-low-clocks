import Collatz.Ledger.PowerAdjacentWalk

/-!
# Adjacent payments on the middle set in the up direction

Generated from exact paths by h1_adjacent_lean.py.
All numerical comparisons and path splits are kernel checked.
-/
namespace CollatzConjecture.PowerAdjacentWalk
set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

abbrev middleUp : Scheme := ⟨.middle, 9714, true, false⟩

namespace MiddleUp7

private theorem n27_0 : Solves middleUp 648 7 :=
  leaf [.A,.H] (by decide +kernel)

private theorem n81_9 : Solves middleUp 1944 223 :=
  leaf [.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_36 : Solves middleUp 5832 871 :=
  leaf [.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_117 : Solves middleUp 5832 2815 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_198 : Solves middleUp 5832 4759 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_36 : Solves middleUp 1944 871 :=
  split n243_36 n243_117 n243_198

private theorem n81_63 : Solves middleUp 1944 1519 :=
  leaf [.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_9 : Solves middleUp 648 223 :=
  split n81_9 n81_36 n81_63

private theorem n27_18 : Solves middleUp 648 439 :=
  leaf [.A,.H] (by decide +kernel)

private theorem n9_0 : Solves middleUp 216 7 :=
  split n27_0 n27_9 n27_18

private theorem n729_3 : Solves middleUp 17496 79 :=
  leaf [.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_246 : Solves middleUp 17496 5911 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.E,.E,.E,.E,.I,.A,.I,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_489 : Solves middleUp 17496 11743 :=
  leaf [.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_3 : Solves middleUp 5832 79 :=
  split n729_3 n729_246 n729_489

private theorem n243_84 : Solves middleUp 5832 2023 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_165 : Solves middleUp 5832 3967 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_3 : Solves middleUp 1944 79 :=
  split n243_3 n243_84 n243_165

private theorem n2187_30 : Solves middleUp 52488 727 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.E,.A,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_759 : Solves middleUp 52488 18223 :=
  leaf [.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1488 : Solves middleUp 52488 35719 :=
  leaf [.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_30 : Solves middleUp 17496 727 :=
  split n2187_30 n2187_759 n2187_1488

private theorem n729_273 : Solves middleUp 17496 6559 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_516 : Solves middleUp 52488 12391 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.A,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1245 : Solves middleUp 157464 29887 :=
  leaf [.E,.I,.U,.E,.I,.I,.E,.I,.I,.A,.H,.H] (by decide +kernel)

private theorem n6561_3432 : Solves middleUp 157464 82375 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.I,.I,.E,.E,.I,.A,.H,.O,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5619 : Solves middleUp 157464 134863 :=
  leaf [.E,.I,.U,.E,.I,.I,.E,.I,.I,.A,.H,.H] (by decide +kernel)

private theorem n2187_1245 : Solves middleUp 52488 29887 :=
  split n6561_1245 n6561_3432 n6561_5619

private theorem n6561_1974 : Solves middleUp 157464 47383 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4161 : Solves middleUp 157464 99871 :=
  leaf [.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_6348 : Solves middleUp 157464 152359 :=
  leaf [.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1974 : Solves middleUp 52488 47383 :=
  split n6561_1974 n6561_4161 n6561_6348

private theorem n729_516 : Solves middleUp 17496 12391 :=
  split n2187_516 n2187_1245 n2187_1974

private theorem n243_30 : Solves middleUp 5832 727 :=
  split n729_30 n729_273 n729_516

private theorem n2187_111 : Solves middleUp 52488 2671 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_840 : Solves middleUp 52488 20167 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1569 : Solves middleUp 52488 37663 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_111 : Solves middleUp 17496 2671 :=
  split n2187_111 n2187_840 n2187_1569

private theorem n2187_354 : Solves middleUp 52488 8503 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1083 : Solves middleUp 157464 25999 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3270 : Solves middleUp 157464 78487 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.O,.O,.O,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5457 : Solves middleUp 157464 130975 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1083 : Solves middleUp 52488 25999 :=
  split n6561_1083 n6561_3270 n6561_5457

private theorem n2187_1812 : Solves middleUp 52488 43495 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_354 : Solves middleUp 17496 8503 :=
  split n2187_354 n2187_1083 n2187_1812

private theorem n729_597 : Solves middleUp 17496 14335 :=
  leaf [.E,.I,.U,.E,.I,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_111 : Solves middleUp 5832 2671 :=
  split n729_111 n729_354 n729_597

private theorem n729_192 : Solves middleUp 17496 4615 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_435 : Solves middleUp 17496 10447 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_678 : Solves middleUp 17496 16279 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_192 : Solves middleUp 5832 4615 :=
  split n729_192 n729_435 n729_678

private theorem n81_30 : Solves middleUp 1944 727 :=
  split n243_30 n243_111 n243_192

private theorem n243_57 : Solves middleUp 5832 1375 :=
  leaf [.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_138 : Solves middleUp 5832 3319 :=
  leaf [.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_219 : Solves middleUp 17496 5263 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_462 : Solves middleUp 17496 11095 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.A,.I,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.I] (by decide +kernel)

private theorem n729_705 : Solves middleUp 17496 16927 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_219 : Solves middleUp 5832 5263 :=
  split n729_219 n729_462 n729_705

private theorem n81_57 : Solves middleUp 1944 1375 :=
  split n243_57 n243_138 n243_219

private theorem n27_3 : Solves middleUp 648 79 :=
  split n81_3 n81_30 n81_57

private theorem n243_12 : Solves middleUp 5832 295 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_93 : Solves middleUp 5832 2239 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_174 : Solves middleUp 17496 4183 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.A,.I,.E,.E,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_417 : Solves middleUp 17496 10015 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_660 : Solves middleUp 17496 15847 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_174 : Solves middleUp 5832 4183 :=
  split n729_174 n729_417 n729_660

private theorem n81_12 : Solves middleUp 1944 295 :=
  split n243_12 n243_93 n243_174

private theorem n81_39 : Solves middleUp 1944 943 :=
  leaf [.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_66 : Solves middleUp 1944 1591 :=
  leaf [.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n27_12 : Solves middleUp 648 295 :=
  split n81_12 n81_39 n81_66

private theorem n6561_21 : Solves middleUp 157464 511 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2208 : Solves middleUp 157464 52999 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_4395 : Solves middleUp 472392 105487 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.A,.I,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n19683_10956 : Solves middleUp 472392 262951 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.A,.I,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n59049_17517 : Solves middleUp 1417176 420415 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n59049_37200 : Solves middleUp 1417176 892807 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n59049_56883 : Solves middleUp 1417176 1365199 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.A,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n19683_17517 : Solves middleUp 472392 420415 :=
  split n59049_17517 n59049_37200 n59049_56883

private theorem n6561_4395 : Solves middleUp 157464 105487 :=
  split n19683_4395 n19683_10956 n19683_17517

private theorem n2187_21 : Solves middleUp 52488 511 :=
  split n6561_21 n6561_2208 n6561_4395

private theorem n6561_750 : Solves middleUp 157464 18007 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_2937 : Solves middleUp 157464 70495 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5124 : Solves middleUp 157464 122983 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.U,.E,.E,.A,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_750 : Solves middleUp 52488 18007 :=
  split n6561_750 n6561_2937 n6561_5124

private theorem n2187_1479 : Solves middleUp 52488 35503 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_21 : Solves middleUp 17496 511 :=
  split n2187_21 n2187_750 n2187_1479

private theorem n729_264 : Solves middleUp 17496 6343 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_507 : Solves middleUp 17496 12175 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_21 : Solves middleUp 5832 511 :=
  split n729_21 n729_264 n729_507

private theorem n6561_102 : Solves middleUp 157464 2455 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.A,.H,.H,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_2289 : Solves middleUp 157464 54943 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_4476 : Solves middleUp 157464 107431 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.A,.H,.H,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_102 : Solves middleUp 52488 2455 :=
  split n6561_102 n6561_2289 n6561_4476

private theorem n2187_831 : Solves middleUp 52488 19951 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1560 : Solves middleUp 52488 37447 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.A,.H,.H,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_102 : Solves middleUp 17496 2455 :=
  split n2187_102 n2187_831 n2187_1560

private theorem n2187_345 : Solves middleUp 52488 8287 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1074 : Solves middleUp 52488 25783 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1803 : Solves middleUp 52488 43279 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_345 : Solves middleUp 17496 8287 :=
  split n2187_345 n2187_1074 n2187_1803

private theorem n2187_588 : Solves middleUp 52488 14119 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1317 : Solves middleUp 52488 31615 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2046 : Solves middleUp 52488 49111 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_588 : Solves middleUp 17496 14119 :=
  split n2187_588 n2187_1317 n2187_2046

private theorem n243_102 : Solves middleUp 5832 2455 :=
  split n729_102 n729_345 n729_588

private theorem n2187_183 : Solves middleUp 52488 4399 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.A,.I,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_912 : Solves middleUp 52488 21895 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1641 : Solves middleUp 52488 39391 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_183 : Solves middleUp 17496 4399 :=
  split n2187_183 n2187_912 n2187_1641

private theorem n6561_426 : Solves middleUp 157464 10231 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2613 : Solves middleUp 157464 62719 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.E,.A,.I,.E,.E,.I,.A,.I,.E,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4800 : Solves middleUp 157464 115207 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_426 : Solves middleUp 52488 10231 :=
  split n6561_426 n6561_2613 n6561_4800

private theorem n2187_1155 : Solves middleUp 52488 27727 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.I,.A,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_1884 : Solves middleUp 157464 45223 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.U,.O,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_4071 : Solves middleUp 157464 97711 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.U,.O,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_6258 : Solves middleUp 157464 150199 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.U,.O,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1884 : Solves middleUp 52488 45223 :=
  split n6561_1884 n6561_4071 n6561_6258

private theorem n729_426 : Solves middleUp 17496 10231 :=
  split n2187_426 n2187_1155 n2187_1884

private theorem n729_669 : Solves middleUp 17496 16063 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_183 : Solves middleUp 5832 4399 :=
  split n729_183 n729_426 n729_669

private theorem n81_21 : Solves middleUp 1944 511 :=
  split n243_21 n243_102 n243_183

private theorem n2187_48 : Solves middleUp 52488 1159 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.U,.O,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_777 : Solves middleUp 52488 18655 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.U,.O,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1506 : Solves middleUp 52488 36151 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_48 : Solves middleUp 17496 1159 :=
  split n2187_48 n2187_777 n2187_1506

private theorem n2187_291 : Solves middleUp 52488 6991 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1020 : Solves middleUp 52488 24487 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1749 : Solves middleUp 52488 41983 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_291 : Solves middleUp 17496 6991 :=
  split n2187_291 n2187_1020 n2187_1749

private theorem n729_534 : Solves middleUp 17496 12823 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n243_48 : Solves middleUp 5832 1159 :=
  split n729_48 n729_291 n729_534

private theorem n243_129 : Solves middleUp 5832 3103 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_210 : Solves middleUp 5832 5047 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_48 : Solves middleUp 1944 1159 :=
  split n243_48 n243_129 n243_210

private theorem n729_75 : Solves middleUp 17496 1807 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.I,.E,.I,.I] (by decide +kernel)

private theorem n729_318 : Solves middleUp 17496 7639 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_561 : Solves middleUp 17496 13471 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_75 : Solves middleUp 5832 1807 :=
  split n729_75 n729_318 n729_561

private theorem n729_156 : Solves middleUp 17496 3751 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_399 : Solves middleUp 52488 9583 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.A,.I,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1128 : Solves middleUp 52488 27079 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1857 : Solves middleUp 52488 44575 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.A,.I,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_399 : Solves middleUp 17496 9583 :=
  split n2187_399 n2187_1128 n2187_1857

private theorem n729_642 : Solves middleUp 17496 15415 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.E,.E,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_156 : Solves middleUp 5832 3751 :=
  split n729_156 n729_399 n729_642

private theorem n243_237 : Solves middleUp 5832 5695 :=
  leaf [.E,.I,.U,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n81_75 : Solves middleUp 1944 1807 :=
  split n243_75 n243_156 n243_237

private theorem n27_21 : Solves middleUp 648 511 :=
  split n81_21 n81_48 n81_75

private theorem n9_3 : Solves middleUp 216 79 :=
  split n27_3 n27_12 n27_21

private theorem n243_6 : Solves middleUp 5832 151 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_87 : Solves middleUp 5832 2095 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_168 : Solves middleUp 17496 4039 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_411 : Solves middleUp 17496 9871 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.I,.I,.I,.I,.E,.I,.I] (by decide +kernel)

private theorem n729_654 : Solves middleUp 17496 15703 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_168 : Solves middleUp 5832 4039 :=
  split n729_168 n729_411 n729_654

private theorem n81_6 : Solves middleUp 1944 151 :=
  split n243_6 n243_87 n243_168

private theorem n243_33 : Solves middleUp 5832 799 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_114 : Solves middleUp 5832 2743 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_195 : Solves middleUp 5832 4687 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_33 : Solves middleUp 1944 799 :=
  split n243_33 n243_114 n243_195

private theorem n2187_60 : Solves middleUp 52488 1447 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_789 : Solves middleUp 52488 18943 :=
  leaf [.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.I,.A,.H,.H,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_1518 : Solves middleUp 52488 36439 :=
  leaf [.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.I,.A,.H,.H,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n729_60 : Solves middleUp 17496 1447 :=
  split n2187_60 n2187_789 n2187_1518

private theorem n2187_303 : Solves middleUp 52488 7279 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.H] (by decide +kernel)

private theorem n2187_1032 : Solves middleUp 52488 24775 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.H] (by decide +kernel)

private theorem n2187_1761 : Solves middleUp 52488 42271 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_303 : Solves middleUp 17496 7279 :=
  split n2187_303 n2187_1032 n2187_1761

private theorem n2187_546 : Solves middleUp 52488 13111 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1275 : Solves middleUp 157464 30607 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_3462 : Solves middleUp 157464 83095 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_5649 : Solves middleUp 157464 135583 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1275 : Solves middleUp 52488 30607 :=
  split n6561_1275 n6561_3462 n6561_5649

private theorem n6561_2004 : Solves middleUp 157464 48103 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4191 : Solves middleUp 157464 100591 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_6378 : Solves middleUp 157464 153079 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2004 : Solves middleUp 52488 48103 :=
  split n6561_2004 n6561_4191 n6561_6378

private theorem n729_546 : Solves middleUp 17496 13111 :=
  split n2187_546 n2187_1275 n2187_2004

private theorem n243_60 : Solves middleUp 5832 1447 :=
  split n729_60 n729_303 n729_546

private theorem n729_141 : Solves middleUp 17496 3391 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_384 : Solves middleUp 52488 9223 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_1113 : Solves middleUp 52488 26719 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1842 : Solves middleUp 52488 44215 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_384 : Solves middleUp 17496 9223 :=
  split n2187_384 n2187_1113 n2187_1842

private theorem n729_627 : Solves middleUp 17496 15055 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_141 : Solves middleUp 5832 3391 :=
  split n729_141 n729_384 n729_627

private theorem n729_222 : Solves middleUp 17496 5335 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n729_465 : Solves middleUp 17496 11167 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.E,.A,.E,.E,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_708 : Solves middleUp 52488 16999 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_1437 : Solves middleUp 52488 34495 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2166 : Solves middleUp 52488 51991 :=
  leaf [.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_708 : Solves middleUp 17496 16999 :=
  split n2187_708 n2187_1437 n2187_2166

private theorem n243_222 : Solves middleUp 5832 5335 :=
  split n729_222 n729_465 n729_708

private theorem n81_60 : Solves middleUp 1944 1447 :=
  split n243_60 n243_141 n243_222

private theorem n27_6 : Solves middleUp 648 151 :=
  split n81_6 n81_33 n81_60

private theorem n81_15 : Solves middleUp 1944 367 :=
  leaf [.E,.I,.U,.A,.H,.H] (by decide +kernel)

private theorem n81_42 : Solves middleUp 1944 1015 :=
  leaf [.E,.I,.U,.A,.H,.H] (by decide +kernel)

private theorem n81_69 : Solves middleUp 1944 1663 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.E,.E,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_15 : Solves middleUp 648 367 :=
  split n81_15 n81_42 n81_69

private theorem n243_24 : Solves middleUp 5832 583 :=
  leaf [.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.A,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_105 : Solves middleUp 5832 2527 :=
  leaf [.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.A,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_186 : Solves middleUp 17496 4471 :=
  leaf [.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H] (by decide +kernel)

private theorem n729_429 : Solves middleUp 17496 10303 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_672 : Solves middleUp 17496 16135 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_186 : Solves middleUp 5832 4471 :=
  split n729_186 n729_429 n729_672

private theorem n81_24 : Solves middleUp 1944 583 :=
  split n243_24 n243_105 n243_186

private theorem n243_51 : Solves middleUp 5832 1231 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_132 : Solves middleUp 17496 3175 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_375 : Solves middleUp 17496 9007 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_618 : Solves middleUp 17496 14839 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_132 : Solves middleUp 5832 3175 :=
  split n729_132 n729_375 n729_618

private theorem n243_213 : Solves middleUp 5832 5119 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_51 : Solves middleUp 1944 1231 :=
  split n243_51 n243_132 n243_213

private theorem n81_78 : Solves middleUp 1944 1879 :=
  leaf [.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_24 : Solves middleUp 648 583 :=
  split n81_24 n81_51 n81_78

private theorem n9_6 : Solves middleUp 216 151 :=
  split n27_6 n27_15 n27_24

private theorem n3_0 : Solves middleUp 72 7 :=
  split n9_0 n9_3 n9_6

private theorem n3_1 : Solves middleUp 72 31 :=
  leaf [.E,.I,.I] (by decide +kernel)

private theorem n81_2 : Solves middleUp 1944 55 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_29 : Solves middleUp 5832 703 :=
  leaf [.E,.I,.E,.I,.A,.H] (by decide +kernel)

private theorem n243_110 : Solves middleUp 5832 2647 :=
  leaf [.E,.I,.E,.I,.A,.H] (by decide +kernel)

private theorem n243_191 : Solves middleUp 5832 4591 :=
  leaf [.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_29 : Solves middleUp 1944 703 :=
  split n243_29 n243_110 n243_191

private theorem n81_56 : Solves middleUp 1944 1351 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n27_2 : Solves middleUp 648 55 :=
  split n81_2 n81_29 n81_56

private theorem n27_11 : Solves middleUp 648 271 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.H] (by decide +kernel)

private theorem n729_20 : Solves middleUp 17496 487 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_263 : Solves middleUp 17496 6319 :=
  leaf [.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_506 : Solves middleUp 17496 12151 :=
  leaf [.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_20 : Solves middleUp 5832 487 :=
  split n729_20 n729_263 n729_506

private theorem n729_101 : Solves middleUp 17496 2431 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.A,.H,.H,.H] (by decide +kernel)

private theorem n729_344 : Solves middleUp 17496 8263 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.A,.H,.H,.H] (by decide +kernel)

private theorem n729_587 : Solves middleUp 17496 14095 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.A,.H,.H,.H] (by decide +kernel)

private theorem n243_101 : Solves middleUp 5832 2431 :=
  split n729_101 n729_344 n729_587

private theorem n729_182 : Solves middleUp 17496 4375 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H] (by decide +kernel)

private theorem n729_425 : Solves middleUp 17496 10207 :=
  leaf [.U,.O,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H] (by decide +kernel)

private theorem n729_668 : Solves middleUp 17496 16039 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_182 : Solves middleUp 5832 4375 :=
  split n729_182 n729_425 n729_668

private theorem n81_20 : Solves middleUp 1944 487 :=
  split n243_20 n243_101 n243_182

private theorem n243_47 : Solves middleUp 5832 1135 :=
  leaf [.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_128 : Solves middleUp 5832 3079 :=
  leaf [.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_209 : Solves middleUp 5832 5023 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_47 : Solves middleUp 1944 1135 :=
  split n243_47 n243_128 n243_209

private theorem n243_74 : Solves middleUp 5832 1783 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.A,.H,.H,.H] (by decide +kernel)

private theorem n243_155 : Solves middleUp 5832 3727 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.H] (by decide +kernel)

private theorem n243_236 : Solves middleUp 5832 5671 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.H] (by decide +kernel)

private theorem n81_74 : Solves middleUp 1944 1783 :=
  split n243_74 n243_155 n243_236

private theorem n27_20 : Solves middleUp 648 487 :=
  split n81_20 n81_47 n81_74

private theorem n9_2 : Solves middleUp 216 55 :=
  split n27_2 n27_11 n27_20

private theorem n27_5 : Solves middleUp 648 127 :=
  leaf [.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_14 : Solves middleUp 17496 343 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.I] (by decide +kernel)

private theorem n729_257 : Solves middleUp 17496 6175 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.I] (by decide +kernel)

private theorem n2187_500 : Solves middleUp 52488 12007 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1229 : Solves middleUp 52488 29503 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1958 : Solves middleUp 52488 46999 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_500 : Solves middleUp 17496 12007 :=
  split n2187_500 n2187_1229 n2187_1958

private theorem n243_14 : Solves middleUp 5832 343 :=
  split n729_14 n729_257 n729_500

private theorem n729_95 : Solves middleUp 17496 2287 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_338 : Solves middleUp 17496 8119 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_581 : Solves middleUp 52488 13951 :=
  leaf [.E,.I,.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1310 : Solves middleUp 52488 31447 :=
  leaf [.E,.E,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2039 : Solves middleUp 52488 48943 :=
  leaf [.E,.E,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_581 : Solves middleUp 17496 13951 :=
  split n2187_581 n2187_1310 n2187_2039

private theorem n243_95 : Solves middleUp 5832 2287 :=
  split n729_95 n729_338 n729_581

private theorem n729_176 : Solves middleUp 17496 4231 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_419 : Solves middleUp 17496 10063 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_662 : Solves middleUp 17496 15895 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.E,.A,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_176 : Solves middleUp 5832 4231 :=
  split n729_176 n729_419 n729_662

private theorem n81_14 : Solves middleUp 1944 343 :=
  split n243_14 n243_95 n243_176

private theorem n729_41 : Solves middleUp 17496 991 :=
  leaf [.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_284 : Solves middleUp 52488 6823 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1013 : Solves middleUp 52488 24319 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1742 : Solves middleUp 52488 41815 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_284 : Solves middleUp 17496 6823 :=
  split n2187_284 n2187_1013 n2187_1742

private theorem n729_527 : Solves middleUp 17496 12655 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_41 : Solves middleUp 5832 991 :=
  split n729_41 n729_284 n729_527

private theorem n729_122 : Solves middleUp 17496 2935 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.A,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_365 : Solves middleUp 52488 8767 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1094 : Solves middleUp 52488 26263 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1823 : Solves middleUp 52488 43759 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_365 : Solves middleUp 17496 8767 :=
  split n2187_365 n2187_1094 n2187_1823

private theorem n729_608 : Solves middleUp 17496 14599 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.A,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_122 : Solves middleUp 5832 2935 :=
  split n729_122 n729_365 n729_608

private theorem n729_203 : Solves middleUp 17496 4879 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.O,.O,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_446 : Solves middleUp 17496 10711 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_689 : Solves middleUp 17496 16543 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_203 : Solves middleUp 5832 4879 :=
  split n729_203 n729_446 n729_689

private theorem n81_41 : Solves middleUp 1944 991 :=
  split n243_41 n243_122 n243_203

private theorem n243_68 : Solves middleUp 5832 1639 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_149 : Solves middleUp 5832 3583 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.E,.A,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_230 : Solves middleUp 5832 5527 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_68 : Solves middleUp 1944 1639 :=
  split n243_68 n243_149 n243_230

private theorem n27_14 : Solves middleUp 648 343 :=
  split n81_14 n81_41 n81_68

private theorem n27_23 : Solves middleUp 648 559 :=
  leaf [.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n9_5 : Solves middleUp 216 127 :=
  split n27_5 n27_14 n27_23

private theorem n729_8 : Solves middleUp 17496 199 :=
  leaf [.E,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_251 : Solves middleUp 17496 6031 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_494 : Solves middleUp 17496 11863 :=
  leaf [.E,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_8 : Solves middleUp 5832 199 :=
  split n729_8 n729_251 n729_494

private theorem n729_89 : Solves middleUp 17496 2143 :=
  leaf [.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_332 : Solves middleUp 52488 7975 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1061 : Solves middleUp 52488 25471 :=
  leaf [.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1790 : Solves middleUp 52488 42967 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_332 : Solves middleUp 17496 7975 :=
  split n2187_332 n2187_1061 n2187_1790

private theorem n729_575 : Solves middleUp 17496 13807 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_89 : Solves middleUp 5832 2143 :=
  split n729_89 n729_332 n729_575

private theorem n2187_170 : Solves middleUp 52488 4087 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_899 : Solves middleUp 52488 21583 :=
  leaf [.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1628 : Solves middleUp 52488 39079 :=
  leaf [.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_170 : Solves middleUp 17496 4087 :=
  split n2187_170 n2187_899 n2187_1628

private theorem n729_413 : Solves middleUp 17496 9919 :=
  leaf [.E,.I,.E,.I,.I,.E,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n6561_656 : Solves middleUp 157464 15751 :=
  leaf [.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_2843 : Solves middleUp 157464 68239 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.I,.E,.A,.I,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_5030 : Solves middleUp 157464 120727 :=
  leaf [.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_656 : Solves middleUp 52488 15751 :=
  split n6561_656 n6561_2843 n6561_5030

private theorem n2187_1385 : Solves middleUp 52488 33247 :=
  leaf [.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_2114 : Solves middleUp 52488 50743 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_656 : Solves middleUp 17496 15751 :=
  split n2187_656 n2187_1385 n2187_2114

private theorem n243_170 : Solves middleUp 5832 4087 :=
  split n729_170 n729_413 n729_656

private theorem n81_8 : Solves middleUp 1944 199 :=
  split n243_8 n243_89 n243_170

private theorem n243_35 : Solves middleUp 5832 847 :=
  leaf [.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_116 : Solves middleUp 5832 2791 :=
  leaf [.E,.I,.E,.I,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n243_197 : Solves middleUp 5832 4735 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_35 : Solves middleUp 1944 847 :=
  split n243_35 n243_116 n243_197

private theorem n2187_62 : Solves middleUp 52488 1495 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_791 : Solves middleUp 52488 18991 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1520 : Solves middleUp 52488 36487 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_62 : Solves middleUp 17496 1495 :=
  split n2187_62 n2187_791 n2187_1520

private theorem n729_305 : Solves middleUp 17496 7327 :=
  leaf [.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_548 : Solves middleUp 17496 13159 :=
  leaf [.E,.I,.E,.I,.E,.E,.E,.A,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_62 : Solves middleUp 5832 1495 :=
  split n729_62 n729_305 n729_548

private theorem n2187_143 : Solves middleUp 52488 3439 :=
  leaf [.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_872 : Solves middleUp 52488 20935 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1601 : Solves middleUp 52488 38431 :=
  leaf [.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_143 : Solves middleUp 17496 3439 :=
  split n2187_143 n2187_872 n2187_1601

private theorem n729_386 : Solves middleUp 17496 9271 :=
  leaf [.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_629 : Solves middleUp 17496 15103 :=
  leaf [.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_143 : Solves middleUp 5832 3439 :=
  split n729_143 n729_386 n729_629

private theorem n729_224 : Solves middleUp 17496 5383 :=
  leaf [.E,.E,.E,.I,.I,.E,.E,.I,.A,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_467 : Solves middleUp 17496 11215 :=
  leaf [.E,.I,.E,.I,.I,.A,.H] (by decide +kernel)

private theorem n729_710 : Solves middleUp 17496 17047 :=
  leaf [.E,.I,.E,.I,.I,.A,.H] (by decide +kernel)

private theorem n243_224 : Solves middleUp 5832 5383 :=
  split n729_224 n729_467 n729_710

private theorem n81_62 : Solves middleUp 1944 1495 :=
  split n243_62 n243_143 n243_224

private theorem n27_8 : Solves middleUp 648 199 :=
  split n81_8 n81_35 n81_62

private theorem n27_17 : Solves middleUp 648 415 :=
  leaf [.E,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n81_26 : Solves middleUp 1944 631 :=
  leaf [.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_53 : Solves middleUp 1944 1279 :=
  leaf [.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_80 : Solves middleUp 5832 1927 :=
  leaf [.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_161 : Solves middleUp 5832 3871 :=
  leaf [.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_242 : Solves middleUp 17496 5815 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_485 : Solves middleUp 17496 11647 :=
  leaf [.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_728 : Solves middleUp 17496 17479 :=
  leaf [.E,.E,.E,.I,.I,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_242 : Solves middleUp 5832 5815 :=
  split n729_242 n729_485 n729_728

private theorem n81_80 : Solves middleUp 1944 1927 :=
  split n243_80 n243_161 n243_242

private theorem n27_26 : Solves middleUp 648 631 :=
  split n81_26 n81_53 n81_80

private theorem n9_8 : Solves middleUp 216 199 :=
  split n27_8 n27_17 n27_26

private theorem n3_2 : Solves middleUp 72 55 :=
  split n9_2 n9_5 n9_8

theorem solved : Solves middleUp 24 7 :=
  split n3_0 n3_1 n3_2

#print axioms solved
end MiddleUp7

namespace MiddleUp15

private theorem n81_0 : Solves middleUp 1944 15 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_27 : Solves middleUp 17496 663 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.A,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_270 : Solves middleUp 17496 6495 :=
  leaf [.U,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_513 : Solves middleUp 17496 12327 :=
  leaf [.U,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_27 : Solves middleUp 5832 663 :=
  split n729_27 n729_270 n729_513

private theorem n729_108 : Solves middleUp 17496 2607 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_351 : Solves middleUp 17496 8439 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_594 : Solves middleUp 17496 14271 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_108 : Solves middleUp 5832 2607 :=
  split n729_108 n729_351 n729_594

private theorem n6561_189 : Solves middleUp 157464 4551 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.A,.I,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2376 : Solves middleUp 157464 57039 :=
  leaf [.U,.O,.E,.E,.I,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4563 : Solves middleUp 157464 109527 :=
  leaf [.U,.O,.E,.E,.I,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_189 : Solves middleUp 52488 4551 :=
  split n6561_189 n6561_2376 n6561_4563

private theorem n2187_918 : Solves middleUp 52488 22047 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1647 : Solves middleUp 52488 39543 :=
  leaf [.U,.O,.E,.E,.I,.E,.A,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_189 : Solves middleUp 17496 4551 :=
  split n2187_189 n2187_918 n2187_1647

private theorem n2187_432 : Solves middleUp 52488 10383 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1161 : Solves middleUp 52488 27879 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1890 : Solves middleUp 157464 45375 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4077 : Solves middleUp 157464 97863 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_6264 : Solves middleUp 157464 150351 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1890 : Solves middleUp 52488 45375 :=
  split n6561_1890 n6561_4077 n6561_6264

private theorem n729_432 : Solves middleUp 17496 10383 :=
  split n2187_432 n2187_1161 n2187_1890

private theorem n2187_675 : Solves middleUp 52488 16215 :=
  leaf [.U,.O,.E,.E,.I,.E,.A,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1404 : Solves middleUp 52488 33711 :=
  leaf [.U,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2133 : Solves middleUp 52488 51207 :=
  leaf [.U,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_675 : Solves middleUp 17496 16215 :=
  split n2187_675 n2187_1404 n2187_2133

private theorem n243_189 : Solves middleUp 5832 4551 :=
  split n729_189 n729_432 n729_675

private theorem n81_27 : Solves middleUp 1944 663 :=
  split n243_27 n243_108 n243_189

private theorem n243_54 : Solves middleUp 5832 1311 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.I,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_135 : Solves middleUp 5832 3255 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_216 : Solves middleUp 5832 5199 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.I,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_54 : Solves middleUp 1944 1311 :=
  split n243_54 n243_135 n243_216

private theorem n27_0 : Solves middleUp 648 15 :=
  split n81_0 n81_27 n81_54

private theorem n729_9 : Solves middleUp 17496 231 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.O,.E,.A,.E,.E,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_252 : Solves middleUp 52488 6063 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_981 : Solves middleUp 52488 23559 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1710 : Solves middleUp 52488 41055 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_252 : Solves middleUp 17496 6063 :=
  split n2187_252 n2187_981 n2187_1710

private theorem n729_495 : Solves middleUp 17496 11895 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_9 : Solves middleUp 5832 231 :=
  split n729_9 n729_252 n729_495

private theorem n243_90 : Solves middleUp 5832 2175 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_171 : Solves middleUp 5832 4119 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_9 : Solves middleUp 1944 231 :=
  split n243_9 n243_90 n243_171

private theorem n6561_36 : Solves middleUp 157464 879 :=
  leaf [.U,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_2223 : Solves middleUp 157464 53367 :=
  leaf [.U,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_4410 : Solves middleUp 157464 105855 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_36 : Solves middleUp 52488 879 :=
  split n6561_36 n6561_2223 n6561_4410

private theorem n2187_765 : Solves middleUp 52488 18375 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1494 : Solves middleUp 52488 35871 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_36 : Solves middleUp 17496 879 :=
  split n2187_36 n2187_765 n2187_1494

private theorem n729_279 : Solves middleUp 17496 6711 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_522 : Solves middleUp 17496 12543 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_36 : Solves middleUp 5832 879 :=
  split n729_36 n729_279 n729_522

private theorem n2187_117 : Solves middleUp 52488 2823 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_846 : Solves middleUp 52488 20319 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.O,.O,.O,.H,.O,.O,.H,.H,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1575 : Solves middleUp 52488 37815 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_117 : Solves middleUp 17496 2823 :=
  split n2187_117 n2187_846 n2187_1575

private theorem n2187_360 : Solves middleUp 52488 8655 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.A,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.A,.H,.O,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.A,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.I,.E,.I,.I,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1089 : Solves middleUp 52488 26151 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1818 : Solves middleUp 52488 43647 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_360 : Solves middleUp 17496 8655 :=
  split n2187_360 n2187_1089 n2187_1818

private theorem n6561_603 : Solves middleUp 157464 14487 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2790 : Solves middleUp 157464 66975 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4977 : Solves middleUp 157464 119463 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_603 : Solves middleUp 52488 14487 :=
  split n6561_603 n6561_2790 n6561_4977

private theorem n2187_1332 : Solves middleUp 52488 31983 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2061 : Solves middleUp 52488 49479 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_603 : Solves middleUp 17496 14487 :=
  split n2187_603 n2187_1332 n2187_2061

private theorem n243_117 : Solves middleUp 5832 2823 :=
  split n729_117 n729_360 n729_603

private theorem n729_198 : Solves middleUp 17496 4767 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_441 : Solves middleUp 17496 10599 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_684 : Solves middleUp 17496 16431 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_198 : Solves middleUp 5832 4767 :=
  split n729_198 n729_441 n729_684

private theorem n81_36 : Solves middleUp 1944 879 :=
  split n243_36 n243_117 n243_198

private theorem n729_63 : Solves middleUp 17496 1527 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.I] (by decide +kernel)

private theorem n729_306 : Solves middleUp 17496 7359 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_549 : Solves middleUp 17496 13191 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_63 : Solves middleUp 5832 1527 :=
  split n729_63 n729_306 n729_549

private theorem n2187_144 : Solves middleUp 52488 3471 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.I,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_873 : Solves middleUp 52488 20967 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1602 : Solves middleUp 52488 38463 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_144 : Solves middleUp 17496 3471 :=
  split n2187_144 n2187_873 n2187_1602

private theorem n729_387 : Solves middleUp 17496 9303 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_630 : Solves middleUp 17496 15135 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_144 : Solves middleUp 5832 3471 :=
  split n729_144 n729_387 n729_630

private theorem n6561_225 : Solves middleUp 157464 5415 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2412 : Solves middleUp 157464 57903 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4599 : Solves middleUp 157464 110391 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_225 : Solves middleUp 52488 5415 :=
  split n6561_225 n6561_2412 n6561_4599

private theorem n2187_954 : Solves middleUp 52488 22911 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1683 : Solves middleUp 52488 40407 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_225 : Solves middleUp 17496 5415 :=
  split n2187_225 n2187_954 n2187_1683

private theorem n2187_468 : Solves middleUp 52488 11247 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1197 : Solves middleUp 52488 28743 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1926 : Solves middleUp 52488 46239 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_468 : Solves middleUp 17496 11247 :=
  split n2187_468 n2187_1197 n2187_1926

private theorem n2187_711 : Solves middleUp 52488 17079 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.A,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.I,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1440 : Solves middleUp 52488 34575 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2169 : Solves middleUp 52488 52071 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_711 : Solves middleUp 17496 17079 :=
  split n2187_711 n2187_1440 n2187_2169

private theorem n243_225 : Solves middleUp 5832 5415 :=
  split n729_225 n729_468 n729_711

private theorem n81_63 : Solves middleUp 1944 1527 :=
  split n243_63 n243_144 n243_225

private theorem n27_9 : Solves middleUp 648 231 :=
  split n81_9 n81_36 n81_63

private theorem n2187_18 : Solves middleUp 52488 447 :=
  leaf [.U,.O,.E,.E,.I,.E,.A,.I,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_747 : Solves middleUp 52488 17943 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1476 : Solves middleUp 52488 35439 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I,.A,.H,.H,.H] (by decide +kernel)

private theorem n729_18 : Solves middleUp 17496 447 :=
  split n2187_18 n2187_747 n2187_1476

private theorem n2187_261 : Solves middleUp 52488 6279 :=
  leaf [.U,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_990 : Solves middleUp 52488 23775 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1719 : Solves middleUp 52488 41271 :=
  leaf [.U,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_261 : Solves middleUp 17496 6279 :=
  split n2187_261 n2187_990 n2187_1719

private theorem n6561_504 : Solves middleUp 157464 12111 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_2691 : Solves middleUp 157464 64599 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n6561_4878 : Solves middleUp 157464 117087 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H] (by decide +kernel)

private theorem n2187_504 : Solves middleUp 52488 12111 :=
  split n6561_504 n6561_2691 n6561_4878

private theorem n2187_1233 : Solves middleUp 52488 29607 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1962 : Solves middleUp 52488 47103 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_504 : Solves middleUp 17496 12111 :=
  split n2187_504 n2187_1233 n2187_1962

private theorem n243_18 : Solves middleUp 5832 447 :=
  split n729_18 n729_261 n729_504

private theorem n6561_99 : Solves middleUp 157464 2391 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.O,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2286 : Solves middleUp 157464 54879 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4473 : Solves middleUp 157464 107367 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_99 : Solves middleUp 52488 2391 :=
  split n6561_99 n6561_2286 n6561_4473

private theorem n6561_828 : Solves middleUp 157464 19887 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3015 : Solves middleUp 157464 72375 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5202 : Solves middleUp 157464 124863 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_828 : Solves middleUp 52488 19887 :=
  split n6561_828 n6561_3015 n6561_5202

private theorem n19683_1557 : Solves middleUp 472392 37383 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_8118 : Solves middleUp 472392 194847 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.A,.I,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n19683_14679 : Solves middleUp 472392 352311 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1557 : Solves middleUp 157464 37383 :=
  split n19683_1557 n19683_8118 n19683_14679

private theorem n6561_3744 : Solves middleUp 157464 89871 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.A,.H,.H,.H] (by decide +kernel)

private theorem n6561_5931 : Solves middleUp 157464 142359 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.I,.A,.H,.H,.H] (by decide +kernel)

private theorem n2187_1557 : Solves middleUp 52488 37383 :=
  split n6561_1557 n6561_3744 n6561_5931

private theorem n729_99 : Solves middleUp 17496 2391 :=
  split n2187_99 n2187_828 n2187_1557

private theorem n2187_342 : Solves middleUp 52488 8223 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1071 : Solves middleUp 157464 25719 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3258 : Solves middleUp 157464 78207 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5445 : Solves middleUp 157464 130695 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1071 : Solves middleUp 52488 25719 :=
  split n6561_1071 n6561_3258 n6561_5445

private theorem n2187_1800 : Solves middleUp 52488 43215 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_342 : Solves middleUp 17496 8223 :=
  split n2187_342 n2187_1071 n2187_1800

private theorem n2187_585 : Solves middleUp 52488 14055 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.I,.E,.I,.A,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1314 : Solves middleUp 52488 31551 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.E,.A,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H] (by decide +kernel)

private theorem n2187_2043 : Solves middleUp 52488 49047 :=
  leaf [.O,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n729_585 : Solves middleUp 17496 14055 :=
  split n2187_585 n2187_1314 n2187_2043

private theorem n243_99 : Solves middleUp 5832 2391 :=
  split n729_99 n729_342 n729_585

private theorem n729_180 : Solves middleUp 17496 4335 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_423 : Solves middleUp 17496 10167 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_666 : Solves middleUp 17496 15999 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_180 : Solves middleUp 5832 4335 :=
  split n729_180 n729_423 n729_666

private theorem n81_18 : Solves middleUp 1944 447 :=
  split n243_18 n243_99 n243_180

private theorem n243_45 : Solves middleUp 5832 1095 :=
  leaf [.U,.E,.I,.I,.U,.A,.H,.H] (by decide +kernel)

private theorem n243_126 : Solves middleUp 5832 3039 :=
  leaf [.U,.E,.I,.I,.U,.A,.H,.H] (by decide +kernel)

private theorem n729_207 : Solves middleUp 17496 4983 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_450 : Solves middleUp 17496 10815 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_693 : Solves middleUp 17496 16647 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_207 : Solves middleUp 5832 4983 :=
  split n729_207 n729_450 n729_693

private theorem n81_45 : Solves middleUp 1944 1095 :=
  split n243_45 n243_126 n243_207

private theorem n729_72 : Solves middleUp 17496 1743 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_315 : Solves middleUp 17496 7575 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.A,.I,.E,.E,.I,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_558 : Solves middleUp 17496 13407 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_72 : Solves middleUp 5832 1743 :=
  split n729_72 n729_315 n729_558

private theorem n729_153 : Solves middleUp 17496 3687 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_396 : Solves middleUp 52488 9519 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1125 : Solves middleUp 52488 27015 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1854 : Solves middleUp 52488 44511 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_396 : Solves middleUp 17496 9519 :=
  split n2187_396 n2187_1125 n2187_1854

private theorem n729_639 : Solves middleUp 17496 15351 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.I,.A,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_153 : Solves middleUp 5832 3687 :=
  split n729_153 n729_396 n729_639

private theorem n2187_234 : Solves middleUp 52488 5631 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_963 : Solves middleUp 52488 23127 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1692 : Solves middleUp 52488 40623 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_234 : Solves middleUp 17496 5631 :=
  split n2187_234 n2187_963 n2187_1692

private theorem n2187_477 : Solves middleUp 52488 11463 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1206 : Solves middleUp 52488 28959 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1935 : Solves middleUp 52488 46455 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_477 : Solves middleUp 17496 11463 :=
  split n2187_477 n2187_1206 n2187_1935

private theorem n2187_720 : Solves middleUp 52488 17295 :=
  leaf [.U,.E,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H] (by decide +kernel)

private theorem n2187_1449 : Solves middleUp 52488 34791 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_2178 : Solves middleUp 52488 52287 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_720 : Solves middleUp 17496 17295 :=
  split n2187_720 n2187_1449 n2187_2178

private theorem n243_234 : Solves middleUp 5832 5631 :=
  split n729_234 n729_477 n729_720

private theorem n81_72 : Solves middleUp 1944 1743 :=
  split n243_72 n243_153 n243_234

private theorem n27_18 : Solves middleUp 648 447 :=
  split n81_18 n81_45 n81_72

private theorem n9_0 : Solves middleUp 216 15 :=
  split n27_0 n27_9 n27_18

private theorem n243_3 : Solves middleUp 5832 87 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_84 : Solves middleUp 17496 2031 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.I,.E,.E,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_327 : Solves middleUp 17496 7863 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.I,.E,.E,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_570 : Solves middleUp 17496 13695 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_84 : Solves middleUp 5832 2031 :=
  split n729_84 n729_327 n729_570

private theorem n243_165 : Solves middleUp 5832 3975 :=
  leaf [.U,.E,.I,.I,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n81_3 : Solves middleUp 1944 87 :=
  split n243_3 n243_84 n243_165

private theorem n729_30 : Solves middleUp 17496 735 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_273 : Solves middleUp 17496 6567 :=
  leaf [.U,.E,.I,.I,.I,.A,.H] (by decide +kernel)

private theorem n729_516 : Solves middleUp 17496 12399 :=
  leaf [.U,.E,.I,.I,.I,.A,.H] (by decide +kernel)

private theorem n243_30 : Solves middleUp 5832 735 :=
  split n729_30 n729_273 n729_516

private theorem n729_111 : Solves middleUp 17496 2679 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_354 : Solves middleUp 17496 8511 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_597 : Solves middleUp 17496 14343 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_111 : Solves middleUp 5832 2679 :=
  split n729_111 n729_354 n729_597

private theorem n729_192 : Solves middleUp 17496 4623 :=
  leaf [.U,.E,.I,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_435 : Solves middleUp 17496 10455 :=
  leaf [.U,.E,.I,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_678 : Solves middleUp 52488 16287 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1407 : Solves middleUp 52488 33783 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2136 : Solves middleUp 52488 51279 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_678 : Solves middleUp 17496 16287 :=
  split n2187_678 n2187_1407 n2187_2136

private theorem n243_192 : Solves middleUp 5832 4623 :=
  split n729_192 n729_435 n729_678

private theorem n81_30 : Solves middleUp 1944 735 :=
  split n243_30 n243_111 n243_192

private theorem n81_57 : Solves middleUp 1944 1383 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.E,.E,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_3 : Solves middleUp 648 87 :=
  split n81_3 n81_30 n81_57

private theorem n27_12 : Solves middleUp 648 303 :=
  leaf [.U,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_21 : Solves middleUp 5832 519 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_102 : Solves middleUp 17496 2463 :=
  leaf [.U,.E,.I,.I,.U,.I,.A,.H,.H] (by decide +kernel)

private theorem n729_345 : Solves middleUp 17496 8295 :=
  leaf [.U,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_588 : Solves middleUp 17496 14127 :=
  leaf [.U,.E,.I,.I,.U,.I,.A,.H,.H] (by decide +kernel)

private theorem n243_102 : Solves middleUp 5832 2463 :=
  split n729_102 n729_345 n729_588

private theorem n243_183 : Solves middleUp 5832 4407 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_21 : Solves middleUp 1944 519 :=
  split n243_21 n243_102 n243_183

private theorem n729_48 : Solves middleUp 17496 1167 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_291 : Solves middleUp 17496 6999 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.O,.E,.A,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_534 : Solves middleUp 17496 12831 :=
  leaf [.U,.E,.I,.I,.U,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_48 : Solves middleUp 5832 1167 :=
  split n729_48 n729_291 n729_534

private theorem n729_129 : Solves middleUp 17496 3111 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_372 : Solves middleUp 17496 8943 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_615 : Solves middleUp 52488 14775 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1344 : Solves middleUp 52488 32271 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2073 : Solves middleUp 52488 49767 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_615 : Solves middleUp 17496 14775 :=
  split n2187_615 n2187_1344 n2187_2073

private theorem n243_129 : Solves middleUp 5832 3111 :=
  split n729_129 n729_372 n729_615

private theorem n2187_210 : Solves middleUp 52488 5055 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_939 : Solves middleUp 52488 22551 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1668 : Solves middleUp 52488 40047 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_210 : Solves middleUp 17496 5055 :=
  split n2187_210 n2187_939 n2187_1668

private theorem n729_453 : Solves middleUp 17496 10887 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_696 : Solves middleUp 17496 16719 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_210 : Solves middleUp 5832 5055 :=
  split n729_210 n729_453 n729_696

private theorem n81_48 : Solves middleUp 1944 1167 :=
  split n243_48 n243_129 n243_210

private theorem n2187_75 : Solves middleUp 52488 1815 :=
  leaf [.U,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_804 : Solves middleUp 52488 19311 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1533 : Solves middleUp 52488 36807 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_75 : Solves middleUp 17496 1815 :=
  split n2187_75 n2187_804 n2187_1533

private theorem n729_318 : Solves middleUp 17496 7647 :=
  leaf [.U,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_561 : Solves middleUp 17496 13479 :=
  leaf [.U,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_75 : Solves middleUp 5832 1815 :=
  split n729_75 n729_318 n729_561

private theorem n729_156 : Solves middleUp 17496 3759 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_399 : Solves middleUp 52488 9591 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1128 : Solves middleUp 52488 27087 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1857 : Solves middleUp 52488 44583 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_399 : Solves middleUp 17496 9591 :=
  split n2187_399 n2187_1128 n2187_1857

private theorem n729_642 : Solves middleUp 17496 15423 :=
  leaf [.U,.E,.I,.I,.U,.O,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_156 : Solves middleUp 5832 3759 :=
  split n729_156 n729_399 n729_642

private theorem n729_237 : Solves middleUp 17496 5703 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_480 : Solves middleUp 17496 11535 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_723 : Solves middleUp 17496 17367 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_237 : Solves middleUp 5832 5703 :=
  split n729_237 n729_480 n729_723

private theorem n81_75 : Solves middleUp 1944 1815 :=
  split n243_75 n243_156 n243_237

private theorem n27_21 : Solves middleUp 648 519 :=
  split n81_21 n81_48 n81_75

private theorem n9_3 : Solves middleUp 216 87 :=
  split n27_3 n27_12 n27_21

private theorem n243_6 : Solves middleUp 5832 159 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_87 : Solves middleUp 5832 2103 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_168 : Solves middleUp 17496 4047 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_411 : Solves middleUp 17496 9879 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_654 : Solves middleUp 52488 15711 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_1383 : Solves middleUp 157464 33207 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3570 : Solves middleUp 157464 85695 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5757 : Solves middleUp 157464 138183 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1383 : Solves middleUp 52488 33207 :=
  split n6561_1383 n6561_3570 n6561_5757

private theorem n2187_2112 : Solves middleUp 52488 50703 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_654 : Solves middleUp 17496 15711 :=
  split n2187_654 n2187_1383 n2187_2112

private theorem n243_168 : Solves middleUp 5832 4047 :=
  split n729_168 n729_411 n729_654

private theorem n81_6 : Solves middleUp 1944 159 :=
  split n243_6 n243_87 n243_168

private theorem n729_33 : Solves middleUp 17496 807 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_276 : Solves middleUp 17496 6639 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_519 : Solves middleUp 17496 12471 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_33 : Solves middleUp 5832 807 :=
  split n729_33 n729_276 n729_519

private theorem n729_114 : Solves middleUp 17496 2751 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_357 : Solves middleUp 17496 8583 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.A,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_600 : Solves middleUp 17496 14415 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_114 : Solves middleUp 5832 2751 :=
  split n729_114 n729_357 n729_600

private theorem n243_195 : Solves middleUp 5832 4695 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.E,.A,.I,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_33 : Solves middleUp 1944 807 :=
  split n243_33 n243_114 n243_195

private theorem n2187_60 : Solves middleUp 52488 1455 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_789 : Solves middleUp 52488 18951 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1518 : Solves middleUp 52488 36447 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_60 : Solves middleUp 17496 1455 :=
  split n2187_60 n2187_789 n2187_1518

private theorem n729_303 : Solves middleUp 17496 7287 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n729_546 : Solves middleUp 17496 13119 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_60 : Solves middleUp 5832 1455 :=
  split n729_60 n729_303 n729_546

private theorem n729_141 : Solves middleUp 17496 3399 :=
  leaf [.U,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_384 : Solves middleUp 17496 9231 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_627 : Solves middleUp 17496 15063 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_141 : Solves middleUp 5832 3399 :=
  split n729_141 n729_384 n729_627

private theorem n2187_222 : Solves middleUp 52488 5343 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_951 : Solves middleUp 52488 22839 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1680 : Solves middleUp 52488 40335 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_222 : Solves middleUp 17496 5343 :=
  split n2187_222 n2187_951 n2187_1680

private theorem n2187_465 : Solves middleUp 52488 11175 :=
  leaf [.O,.E,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.H] (by decide +kernel)

private theorem n2187_1194 : Solves middleUp 52488 28671 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.H] (by decide +kernel)

private theorem n6561_1923 : Solves middleUp 157464 46167 :=
  leaf [.O,.E,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_4110 : Solves middleUp 157464 98655 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6297 : Solves middleUp 157464 151143 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1923 : Solves middleUp 52488 46167 :=
  split n6561_1923 n6561_4110 n6561_6297

private theorem n729_465 : Solves middleUp 17496 11175 :=
  split n2187_465 n2187_1194 n2187_1923

private theorem n6561_708 : Solves middleUp 157464 17007 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_2895 : Solves middleUp 157464 69495 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5082 : Solves middleUp 157464 121983 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_708 : Solves middleUp 52488 17007 :=
  split n6561_708 n6561_2895 n6561_5082

private theorem n6561_1437 : Solves middleUp 157464 34503 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n6561_3624 : Solves middleUp 157464 86991 :=
  leaf [.U,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.E,.E,.I,.I,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n6561_5811 : Solves middleUp 157464 139479 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1437 : Solves middleUp 52488 34503 :=
  split n6561_1437 n6561_3624 n6561_5811

private theorem n6561_2166 : Solves middleUp 157464 51999 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_4353 : Solves middleUp 157464 104487 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.E,.A,.I,.E,.E,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6540 : Solves middleUp 157464 156975 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_2166 : Solves middleUp 52488 51999 :=
  split n6561_2166 n6561_4353 n6561_6540

private theorem n729_708 : Solves middleUp 17496 17007 :=
  split n2187_708 n2187_1437 n2187_2166

private theorem n243_222 : Solves middleUp 5832 5343 :=
  split n729_222 n729_465 n729_708

private theorem n81_60 : Solves middleUp 1944 1455 :=
  split n243_60 n243_141 n243_222

private theorem n27_6 : Solves middleUp 648 159 :=
  split n81_6 n81_33 n81_60

private theorem n243_15 : Solves middleUp 5832 375 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_96 : Solves middleUp 52488 2319 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_825 : Solves middleUp 52488 19815 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1554 : Solves middleUp 52488 37311 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_96 : Solves middleUp 17496 2319 :=
  split n2187_96 n2187_825 n2187_1554

private theorem n729_339 : Solves middleUp 17496 8151 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_582 : Solves middleUp 17496 13983 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_96 : Solves middleUp 5832 2319 :=
  split n729_96 n729_339 n729_582

private theorem n243_177 : Solves middleUp 5832 4263 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_15 : Solves middleUp 1944 375 :=
  split n243_15 n243_96 n243_177

private theorem n2187_42 : Solves middleUp 52488 1023 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.A,.H,.H,.I,.E,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_771 : Solves middleUp 52488 18519 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1500 : Solves middleUp 52488 36015 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_42 : Solves middleUp 17496 1023 :=
  split n2187_42 n2187_771 n2187_1500

private theorem n729_285 : Solves middleUp 17496 6855 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_528 : Solves middleUp 17496 12687 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_42 : Solves middleUp 5832 1023 :=
  split n729_42 n729_285 n729_528

private theorem n6561_123 : Solves middleUp 157464 2967 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.A,.H,.H,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n6561_2310 : Solves middleUp 157464 55455 :=
  leaf [.O,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.A,.I,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H] (by decide +kernel)

private theorem n6561_4497 : Solves middleUp 157464 107943 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.A,.H,.H,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_123 : Solves middleUp 52488 2967 :=
  split n6561_123 n6561_2310 n6561_4497

private theorem n2187_852 : Solves middleUp 52488 20463 :=
  leaf [.U,.E,.E,.A,.E,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1581 : Solves middleUp 52488 37959 :=
  leaf [.U,.E,.E,.A,.E,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_123 : Solves middleUp 17496 2967 :=
  split n2187_123 n2187_852 n2187_1581

private theorem n729_366 : Solves middleUp 17496 8799 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_609 : Solves middleUp 17496 14631 :=
  leaf [.U,.E,.E,.A,.E,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_123 : Solves middleUp 5832 2967 :=
  split n729_123 n729_366 n729_609

private theorem n2187_204 : Solves middleUp 52488 4911 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_933 : Solves middleUp 52488 22407 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1662 : Solves middleUp 52488 39903 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_204 : Solves middleUp 17496 4911 :=
  split n2187_204 n2187_933 n2187_1662

private theorem n729_447 : Solves middleUp 17496 10743 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_690 : Solves middleUp 52488 16575 :=
  leaf [.U,.E,.E,.A,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1419 : Solves middleUp 52488 34071 :=
  leaf [.U,.E,.E,.A,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H] (by decide +kernel)

private theorem n2187_2148 : Solves middleUp 52488 51567 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_690 : Solves middleUp 17496 16575 :=
  split n2187_690 n2187_1419 n2187_2148

private theorem n243_204 : Solves middleUp 5832 4911 :=
  split n729_204 n729_447 n729_690

private theorem n81_42 : Solves middleUp 1944 1023 :=
  split n243_42 n243_123 n243_204

private theorem n729_69 : Solves middleUp 17496 1671 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_312 : Solves middleUp 17496 7503 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_555 : Solves middleUp 17496 13335 :=
  leaf [.U,.E,.E,.A,.E,.E,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_69 : Solves middleUp 5832 1671 :=
  split n729_69 n729_312 n729_555

private theorem n243_150 : Solves middleUp 5832 3615 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H] (by decide +kernel)

private theorem n243_231 : Solves middleUp 5832 5559 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H] (by decide +kernel)

private theorem n81_69 : Solves middleUp 1944 1671 :=
  split n243_69 n243_150 n243_231

private theorem n27_15 : Solves middleUp 648 375 :=
  split n81_15 n81_42 n81_69

private theorem n729_24 : Solves middleUp 17496 591 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_267 : Solves middleUp 17496 6423 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_510 : Solves middleUp 17496 12255 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_24 : Solves middleUp 5832 591 :=
  split n729_24 n729_267 n729_510

private theorem n729_105 : Solves middleUp 17496 2535 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_348 : Solves middleUp 17496 8367 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_591 : Solves middleUp 52488 14199 :=
  leaf [.U,.E,.E,.A,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.O,.O,.O,.H,.O,.O,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1320 : Solves middleUp 52488 31695 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2049 : Solves middleUp 52488 49191 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_591 : Solves middleUp 17496 14199 :=
  split n2187_591 n2187_1320 n2187_2049

private theorem n243_105 : Solves middleUp 5832 2535 :=
  split n729_105 n729_348 n729_591

private theorem n2187_186 : Solves middleUp 52488 4479 :=
  leaf [.U,.E,.E,.A,.I,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_915 : Solves middleUp 52488 21975 :=
  leaf [.U,.E,.E,.A,.I,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1644 : Solves middleUp 52488 39471 :=
  leaf [.U,.E,.E,.A,.I,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_186 : Solves middleUp 17496 4479 :=
  split n2187_186 n2187_915 n2187_1644

private theorem n729_429 : Solves middleUp 17496 10311 :=
  leaf [.O,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_672 : Solves middleUp 17496 16143 :=
  leaf [.O,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_186 : Solves middleUp 5832 4479 :=
  split n729_186 n729_429 n729_672

private theorem n81_24 : Solves middleUp 1944 591 :=
  split n243_24 n243_105 n243_186

private theorem n2187_51 : Solves middleUp 52488 1239 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_780 : Solves middleUp 52488 18735 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1509 : Solves middleUp 52488 36231 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_51 : Solves middleUp 17496 1239 :=
  split n2187_51 n2187_780 n2187_1509

private theorem n2187_294 : Solves middleUp 52488 7071 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1023 : Solves middleUp 157464 24567 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H,.I,.U,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3210 : Solves middleUp 157464 77055 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5397 : Solves middleUp 157464 129543 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1023 : Solves middleUp 52488 24567 :=
  split n6561_1023 n6561_3210 n6561_5397

private theorem n2187_1752 : Solves middleUp 52488 42063 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_294 : Solves middleUp 17496 7071 :=
  split n2187_294 n2187_1023 n2187_1752

private theorem n6561_537 : Solves middleUp 157464 12903 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_2724 : Solves middleUp 157464 65391 :=
  leaf [.O,.E,.E,.E,.E,.E,.A,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_4911 : Solves middleUp 157464 117879 :=
  leaf [.O,.E,.E,.E,.E,.E,.A,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_537 : Solves middleUp 52488 12903 :=
  split n6561_537 n6561_2724 n6561_4911

private theorem n6561_1266 : Solves middleUp 157464 30399 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_3453 : Solves middleUp 157464 82887 :=
  leaf [.U,.E,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_5640 : Solves middleUp 157464 135375 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H] (by decide +kernel)

private theorem n2187_1266 : Solves middleUp 52488 30399 :=
  split n6561_1266 n6561_3453 n6561_5640

private theorem n6561_1995 : Solves middleUp 157464 47895 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4182 : Solves middleUp 157464 100383 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.I,.I,.I,.I,.E,.A,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6369 : Solves middleUp 157464 152871 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1995 : Solves middleUp 52488 47895 :=
  split n6561_1995 n6561_4182 n6561_6369

private theorem n729_537 : Solves middleUp 17496 12903 :=
  split n2187_537 n2187_1266 n2187_1995

private theorem n243_51 : Solves middleUp 5832 1239 :=
  split n729_51 n729_294 n729_537

private theorem n2187_132 : Solves middleUp 52488 3183 :=
  leaf [.O,.E,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_861 : Solves middleUp 52488 20679 :=
  leaf [.O,.E,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1590 : Solves middleUp 52488 38175 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_132 : Solves middleUp 17496 3183 :=
  split n2187_132 n2187_861 n2187_1590

private theorem n729_375 : Solves middleUp 17496 9015 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_618 : Solves middleUp 17496 14847 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_132 : Solves middleUp 5832 3183 :=
  split n729_132 n729_375 n729_618

private theorem n729_213 : Solves middleUp 17496 5127 :=
  leaf [.U,.E,.I,.E,.E,.I,.I,.A,.H,.H,.I] (by decide +kernel)

private theorem n729_456 : Solves middleUp 17496 10959 :=
  leaf [.U,.E,.I,.E,.E,.I,.I,.A,.H,.H,.I] (by decide +kernel)

private theorem n729_699 : Solves middleUp 17496 16791 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_213 : Solves middleUp 5832 5127 :=
  split n729_213 n729_456 n729_699

private theorem n81_51 : Solves middleUp 1944 1239 :=
  split n243_51 n243_132 n243_213

private theorem n243_78 : Solves middleUp 5832 1887 :=
  leaf [.U,.E,.I,.I,.A,.H] (by decide +kernel)

private theorem n243_159 : Solves middleUp 5832 3831 :=
  leaf [.U,.E,.I,.I,.A,.H] (by decide +kernel)

private theorem n729_240 : Solves middleUp 17496 5775 :=
  leaf [.U,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_483 : Solves middleUp 17496 11607 :=
  leaf [.U,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_726 : Solves middleUp 52488 17439 :=
  leaf [.U,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1455 : Solves middleUp 52488 34935 :=
  leaf [.U,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2184 : Solves middleUp 52488 52431 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_726 : Solves middleUp 17496 17439 :=
  split n2187_726 n2187_1455 n2187_2184

private theorem n243_240 : Solves middleUp 5832 5775 :=
  split n729_240 n729_483 n729_726

private theorem n81_78 : Solves middleUp 1944 1887 :=
  split n243_78 n243_159 n243_240

private theorem n27_24 : Solves middleUp 648 591 :=
  split n81_24 n81_51 n81_78

private theorem n9_6 : Solves middleUp 216 159 :=
  split n27_6 n27_15 n27_24

private theorem n3_0 : Solves middleUp 72 15 :=
  split n9_0 n9_3 n9_6

private theorem n729_1 : Solves middleUp 17496 39 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_244 : Solves middleUp 17496 5871 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_487 : Solves middleUp 17496 11703 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_1 : Solves middleUp 5832 39 :=
  split n729_1 n729_244 n729_487

private theorem n729_82 : Solves middleUp 17496 1983 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.I] (by decide +kernel)

private theorem n729_325 : Solves middleUp 17496 7815 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.I] (by decide +kernel)

private theorem n2187_568 : Solves middleUp 52488 13647 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_1297 : Solves middleUp 157464 31143 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_3484 : Solves middleUp 157464 83631 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5671 : Solves middleUp 157464 136119 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1297 : Solves middleUp 52488 31143 :=
  split n6561_1297 n6561_3484 n6561_5671

private theorem n2187_2026 : Solves middleUp 52488 48639 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_568 : Solves middleUp 17496 13647 :=
  split n2187_568 n2187_1297 n2187_2026

private theorem n243_82 : Solves middleUp 5832 1983 :=
  split n729_82 n729_325 n729_568

private theorem n2187_163 : Solves middleUp 52488 3927 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_892 : Solves middleUp 52488 21423 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1621 : Solves middleUp 52488 38919 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.A,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_163 : Solves middleUp 17496 3927 :=
  split n2187_163 n2187_892 n2187_1621

private theorem n2187_406 : Solves middleUp 52488 9759 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1135 : Solves middleUp 52488 27255 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1864 : Solves middleUp 52488 44751 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_406 : Solves middleUp 17496 9759 :=
  split n2187_406 n2187_1135 n2187_1864

private theorem n729_649 : Solves middleUp 17496 15591 :=
  leaf [.U,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_163 : Solves middleUp 5832 3927 :=
  split n729_163 n729_406 n729_649

private theorem n81_1 : Solves middleUp 1944 39 :=
  split n243_1 n243_82 n243_163

private theorem n243_28 : Solves middleUp 5832 687 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_109 : Solves middleUp 5832 2631 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_190 : Solves middleUp 52488 4575 :=
  leaf [.U,.O,.O,.E,.A,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_919 : Solves middleUp 52488 22071 :=
  leaf [.U,.O,.O,.E,.A,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1648 : Solves middleUp 52488 39567 :=
  leaf [.U,.O,.O,.E,.A,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n729_190 : Solves middleUp 17496 4575 :=
  split n2187_190 n2187_919 n2187_1648

private theorem n2187_433 : Solves middleUp 52488 10407 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1162 : Solves middleUp 52488 27903 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1891 : Solves middleUp 52488 45399 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_433 : Solves middleUp 17496 10407 :=
  split n2187_433 n2187_1162 n2187_1891

private theorem n2187_676 : Solves middleUp 52488 16239 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1405 : Solves middleUp 52488 33735 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2134 : Solves middleUp 52488 51231 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_676 : Solves middleUp 17496 16239 :=
  split n2187_676 n2187_1405 n2187_2134

private theorem n243_190 : Solves middleUp 5832 4575 :=
  split n729_190 n729_433 n729_676

private theorem n81_28 : Solves middleUp 1944 687 :=
  split n243_28 n243_109 n243_190

private theorem n243_55 : Solves middleUp 5832 1335 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_136 : Solves middleUp 5832 3279 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_217 : Solves middleUp 17496 5223 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_460 : Solves middleUp 52488 11055 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1189 : Solves middleUp 52488 28551 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_1918 : Solves middleUp 52488 46047 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_460 : Solves middleUp 17496 11055 :=
  split n2187_460 n2187_1189 n2187_1918

private theorem n729_703 : Solves middleUp 17496 16887 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_217 : Solves middleUp 5832 5223 :=
  split n729_217 n729_460 n729_703

private theorem n81_55 : Solves middleUp 1944 1335 :=
  split n243_55 n243_136 n243_217

private theorem n27_1 : Solves middleUp 648 39 :=
  split n81_1 n81_28 n81_55

private theorem n729_10 : Solves middleUp 17496 255 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.O,.E,.A,.I,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_253 : Solves middleUp 17496 6087 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_496 : Solves middleUp 17496 11919 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_10 : Solves middleUp 5832 255 :=
  split n729_10 n729_253 n729_496

private theorem n729_91 : Solves middleUp 17496 2199 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_334 : Solves middleUp 17496 8031 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_577 : Solves middleUp 52488 13863 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_1306 : Solves middleUp 157464 31359 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3493 : Solves middleUp 157464 83847 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5680 : Solves middleUp 157464 136335 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1306 : Solves middleUp 52488 31359 :=
  split n6561_1306 n6561_3493 n6561_5680

private theorem n2187_2035 : Solves middleUp 52488 48855 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_577 : Solves middleUp 17496 13863 :=
  split n2187_577 n2187_1306 n2187_2035

private theorem n243_91 : Solves middleUp 5832 2199 :=
  split n729_91 n729_334 n729_577

private theorem n729_172 : Solves middleUp 17496 4143 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_415 : Solves middleUp 52488 9975 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1144 : Solves middleUp 157464 27471 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3331 : Solves middleUp 157464 79959 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5518 : Solves middleUp 157464 132447 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.A,.H,.H,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.U,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1144 : Solves middleUp 52488 27471 :=
  split n6561_1144 n6561_3331 n6561_5518

private theorem n2187_1873 : Solves middleUp 52488 44967 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.I,.A,.H,.H,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_415 : Solves middleUp 17496 9975 :=
  split n2187_415 n2187_1144 n2187_1873

private theorem n729_658 : Solves middleUp 17496 15807 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_172 : Solves middleUp 5832 4143 :=
  split n729_172 n729_415 n729_658

private theorem n81_10 : Solves middleUp 1944 255 :=
  split n243_10 n243_91 n243_172

private theorem n81_37 : Solves middleUp 1944 903 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_64 : Solves middleUp 5832 1551 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.A,.H,.H] (by decide +kernel)

private theorem n243_145 : Solves middleUp 5832 3495 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.A,.H,.H] (by decide +kernel)

private theorem n243_226 : Solves middleUp 5832 5439 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_64 : Solves middleUp 1944 1551 :=
  split n243_64 n243_145 n243_226

private theorem n27_10 : Solves middleUp 648 255 :=
  split n81_10 n81_37 n81_64

private theorem n729_19 : Solves middleUp 17496 471 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_262 : Solves middleUp 17496 6303 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_505 : Solves middleUp 17496 12135 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_19 : Solves middleUp 5832 471 :=
  split n729_19 n729_262 n729_505

private theorem n729_100 : Solves middleUp 17496 2415 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.H] (by decide +kernel)

private theorem n2187_343 : Solves middleUp 52488 8247 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1072 : Solves middleUp 52488 25743 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1801 : Solves middleUp 52488 43239 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_343 : Solves middleUp 17496 8247 :=
  split n2187_343 n2187_1072 n2187_1801

private theorem n729_586 : Solves middleUp 17496 14079 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_100 : Solves middleUp 5832 2415 :=
  split n729_100 n729_343 n729_586

private theorem n2187_181 : Solves middleUp 52488 4359 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_910 : Solves middleUp 52488 21855 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1639 : Solves middleUp 52488 39351 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_181 : Solves middleUp 17496 4359 :=
  split n2187_181 n2187_910 n2187_1639

private theorem n729_424 : Solves middleUp 17496 10191 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n2187_667 : Solves middleUp 52488 16023 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1396 : Solves middleUp 52488 33519 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2125 : Solves middleUp 52488 51015 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_667 : Solves middleUp 17496 16023 :=
  split n2187_667 n2187_1396 n2187_2125

private theorem n243_181 : Solves middleUp 5832 4359 :=
  split n729_181 n729_424 n729_667

private theorem n81_19 : Solves middleUp 1944 471 :=
  split n243_19 n243_100 n243_181

private theorem n729_46 : Solves middleUp 17496 1119 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_289 : Solves middleUp 17496 6951 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.H,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_532 : Solves middleUp 17496 12783 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_46 : Solves middleUp 5832 1119 :=
  split n729_46 n729_289 n729_532

private theorem n2187_127 : Solves middleUp 52488 3063 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n2187_856 : Solves middleUp 52488 20559 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1585 : Solves middleUp 52488 38055 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n729_127 : Solves middleUp 17496 3063 :=
  split n2187_127 n2187_856 n2187_1585

private theorem n2187_370 : Solves middleUp 52488 8895 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1099 : Solves middleUp 52488 26391 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1828 : Solves middleUp 52488 43887 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_370 : Solves middleUp 17496 8895 :=
  split n2187_370 n2187_1099 n2187_1828

private theorem n6561_613 : Solves middleUp 157464 14727 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I] (by decide +kernel)

private theorem n6561_2800 : Solves middleUp 157464 67215 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I] (by decide +kernel)

private theorem n6561_4987 : Solves middleUp 157464 119703 :=
  leaf [.U,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_613 : Solves middleUp 52488 14727 :=
  split n6561_613 n6561_2800 n6561_4987

private theorem n6561_1342 : Solves middleUp 157464 32223 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.I,.I] (by decide +kernel)

private theorem n6561_3529 : Solves middleUp 157464 84711 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5716 : Solves middleUp 157464 137199 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1342 : Solves middleUp 52488 32223 :=
  split n6561_1342 n6561_3529 n6561_5716

private theorem n6561_2071 : Solves middleUp 157464 49719 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4258 : Solves middleUp 157464 102207 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_6445 : Solves middleUp 157464 154695 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2071 : Solves middleUp 52488 49719 :=
  split n6561_2071 n6561_4258 n6561_6445

private theorem n729_613 : Solves middleUp 17496 14727 :=
  split n2187_613 n2187_1342 n2187_2071

private theorem n243_127 : Solves middleUp 5832 3063 :=
  split n729_127 n729_370 n729_613

private theorem n729_208 : Solves middleUp 17496 5007 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_451 : Solves middleUp 52488 10839 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1180 : Solves middleUp 52488 28335 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1909 : Solves middleUp 52488 45831 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_451 : Solves middleUp 17496 10839 :=
  split n2187_451 n2187_1180 n2187_1909

private theorem n729_694 : Solves middleUp 17496 16671 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_208 : Solves middleUp 5832 5007 :=
  split n729_208 n729_451 n729_694

private theorem n81_46 : Solves middleUp 1944 1119 :=
  split n243_46 n243_127 n243_208

private theorem n729_73 : Solves middleUp 17496 1767 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_316 : Solves middleUp 17496 7599 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_559 : Solves middleUp 17496 13431 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_73 : Solves middleUp 5832 1767 :=
  split n729_73 n729_316 n729_559

private theorem n729_154 : Solves middleUp 17496 3711 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_397 : Solves middleUp 17496 9543 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_640 : Solves middleUp 52488 15375 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1369 : Solves middleUp 52488 32871 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2098 : Solves middleUp 52488 50367 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_640 : Solves middleUp 17496 15375 :=
  split n2187_640 n2187_1369 n2187_2098

private theorem n243_154 : Solves middleUp 5832 3711 :=
  split n729_154 n729_397 n729_640

private theorem n243_235 : Solves middleUp 5832 5655 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_73 : Solves middleUp 1944 1767 :=
  split n243_73 n243_154 n243_235

private theorem n27_19 : Solves middleUp 648 471 :=
  split n81_19 n81_46 n81_73

private theorem n9_1 : Solves middleUp 216 39 :=
  split n27_1 n27_10 n27_19

private theorem n81_4 : Solves middleUp 1944 111 :=
  leaf [.U,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_31 : Solves middleUp 1944 759 :=
  leaf [.U,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_58 : Solves middleUp 5832 1407 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_139 : Solves middleUp 5832 3351 :=
  leaf [.U,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_220 : Solves middleUp 5832 5295 :=
  leaf [.U,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_58 : Solves middleUp 1944 1407 :=
  split n243_58 n243_139 n243_220

private theorem n27_4 : Solves middleUp 648 111 :=
  split n81_4 n81_31 n81_58

private theorem n27_13 : Solves middleUp 648 327 :=
  leaf [.U,.A,.H,.H] (by decide +kernel)

private theorem n27_22 : Solves middleUp 648 543 :=
  leaf [.U,.A,.H,.H] (by decide +kernel)

private theorem n9_4 : Solves middleUp 216 111 :=
  split n27_4 n27_13 n27_22

private theorem n81_7 : Solves middleUp 1944 183 :=
  leaf [.U,.O,.E,.E,.I,.I,.A,.H,.H,.I] (by decide +kernel)

private theorem n243_34 : Solves middleUp 5832 831 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n243_115 : Solves middleUp 5832 2775 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_196 : Solves middleUp 17496 4719 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_439 : Solves middleUp 17496 10551 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_682 : Solves middleUp 17496 16383 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_196 : Solves middleUp 5832 4719 :=
  split n729_196 n729_439 n729_682

private theorem n81_34 : Solves middleUp 1944 831 :=
  split n243_34 n243_115 n243_196

private theorem n81_61 : Solves middleUp 1944 1479 :=
  leaf [.U,.O,.E,.E,.I,.I,.A,.H,.H,.I] (by decide +kernel)

private theorem n27_7 : Solves middleUp 648 183 :=
  split n81_7 n81_34 n81_61

private theorem n6561_16 : Solves middleUp 157464 399 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_2203 : Solves middleUp 157464 52887 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_4390 : Solves middleUp 157464 105375 :=
  leaf [.U,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_16 : Solves middleUp 52488 399 :=
  split n6561_16 n6561_2203 n6561_4390

private theorem n2187_745 : Solves middleUp 52488 17895 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1474 : Solves middleUp 52488 35391 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_16 : Solves middleUp 17496 399 :=
  split n2187_16 n2187_745 n2187_1474

private theorem n729_259 : Solves middleUp 17496 6231 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_502 : Solves middleUp 17496 12063 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n243_16 : Solves middleUp 5832 399 :=
  split n729_16 n729_259 n729_502

private theorem n2187_97 : Solves middleUp 52488 2343 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_826 : Solves middleUp 52488 19839 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1555 : Solves middleUp 52488 37335 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_97 : Solves middleUp 17496 2343 :=
  split n2187_97 n2187_826 n2187_1555

private theorem n2187_340 : Solves middleUp 52488 8175 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1069 : Solves middleUp 52488 25671 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1798 : Solves middleUp 157464 43167 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.I,.E,.E,.E,.I,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_3985 : Solves middleUp 157464 95655 :=
  leaf [.U,.O,.E,.E,.E,.A,.I,.E,.E,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_6172 : Solves middleUp 157464 148143 :=
  leaf [.U,.O,.E,.E,.E,.A,.I,.E,.E,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1798 : Solves middleUp 52488 43167 :=
  split n6561_1798 n6561_3985 n6561_6172

private theorem n729_340 : Solves middleUp 17496 8175 :=
  split n2187_340 n2187_1069 n2187_1798

private theorem n2187_583 : Solves middleUp 52488 14007 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.E,.A,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1312 : Solves middleUp 52488 31503 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.O,.E,.A,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_2041 : Solves middleUp 52488 48999 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_583 : Solves middleUp 17496 14007 :=
  split n2187_583 n2187_1312 n2187_2041

private theorem n243_97 : Solves middleUp 5832 2343 :=
  split n729_97 n729_340 n729_583

private theorem n2187_178 : Solves middleUp 52488 4287 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_907 : Solves middleUp 52488 21783 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1636 : Solves middleUp 157464 39279 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3823 : Solves middleUp 157464 91767 :=
  leaf [.U,.O,.O,.E,.A,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6010 : Solves middleUp 157464 144255 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1636 : Solves middleUp 52488 39279 :=
  split n6561_1636 n6561_3823 n6561_6010

private theorem n729_178 : Solves middleUp 17496 4287 :=
  split n2187_178 n2187_907 n2187_1636

private theorem n729_421 : Solves middleUp 17496 10119 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_664 : Solves middleUp 17496 15951 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_178 : Solves middleUp 5832 4287 :=
  split n729_178 n729_421 n729_664

private theorem n81_16 : Solves middleUp 1944 399 :=
  split n243_16 n243_97 n243_178

private theorem n243_43 : Solves middleUp 5832 1047 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_124 : Solves middleUp 5832 2991 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_205 : Solves middleUp 17496 4935 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_448 : Solves middleUp 52488 10767 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1177 : Solves middleUp 52488 28263 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.A,.I,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1906 : Solves middleUp 52488 45759 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_448 : Solves middleUp 17496 10767 :=
  split n2187_448 n2187_1177 n2187_1906

private theorem n729_691 : Solves middleUp 17496 16599 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_205 : Solves middleUp 5832 4935 :=
  split n729_205 n729_448 n729_691

private theorem n81_43 : Solves middleUp 1944 1047 :=
  split n243_43 n243_124 n243_205

private theorem n729_70 : Solves middleUp 17496 1695 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_313 : Solves middleUp 17496 7527 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_556 : Solves middleUp 17496 13359 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_70 : Solves middleUp 5832 1695 :=
  split n729_70 n729_313 n729_556

private theorem n243_151 : Solves middleUp 5832 3639 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_232 : Solves middleUp 52488 5583 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_961 : Solves middleUp 52488 23079 :=
  leaf [.U,.E,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_1690 : Solves middleUp 52488 40575 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_232 : Solves middleUp 17496 5583 :=
  split n2187_232 n2187_961 n2187_1690

private theorem n729_475 : Solves middleUp 17496 11415 :=
  leaf [.U,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_718 : Solves middleUp 52488 17247 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1447 : Solves middleUp 52488 34743 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2176 : Solves middleUp 52488 52239 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_718 : Solves middleUp 17496 17247 :=
  split n2187_718 n2187_1447 n2187_2176

private theorem n243_232 : Solves middleUp 5832 5583 :=
  split n729_232 n729_475 n729_718

private theorem n81_70 : Solves middleUp 1944 1695 :=
  split n243_70 n243_151 n243_232

private theorem n27_16 : Solves middleUp 648 399 :=
  split n81_16 n81_43 n81_70

private theorem n243_25 : Solves middleUp 5832 615 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n243_106 : Solves middleUp 5832 2559 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n243_187 : Solves middleUp 5832 4503 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_25 : Solves middleUp 1944 615 :=
  split n243_25 n243_106 n243_187

private theorem n729_52 : Solves middleUp 17496 1263 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.E,.A,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n6561_295 : Solves middleUp 157464 7095 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.A,.I,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n19683_2482 : Solves middleUp 472392 59583 :=
  leaf [.U,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n19683_9043 : Solves middleUp 472392 217047 :=
  leaf [.U,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n19683_15604 : Solves middleUp 472392 374511 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.A,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2482 : Solves middleUp 157464 59583 :=
  split n19683_2482 n19683_9043 n19683_15604

private theorem n6561_4669 : Solves middleUp 157464 112071 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.A,.I,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_295 : Solves middleUp 52488 7095 :=
  split n6561_295 n6561_2482 n6561_4669

private theorem n2187_1024 : Solves middleUp 52488 24591 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1753 : Solves middleUp 52488 42087 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_295 : Solves middleUp 17496 7095 :=
  split n2187_295 n2187_1024 n2187_1753

private theorem n729_538 : Solves middleUp 17496 12927 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.E,.A,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n243_52 : Solves middleUp 5832 1263 :=
  split n729_52 n729_295 n729_538

private theorem n729_133 : Solves middleUp 17496 3207 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_376 : Solves middleUp 17496 9039 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_619 : Solves middleUp 17496 14871 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.A,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_133 : Solves middleUp 5832 3207 :=
  split n729_133 n729_376 n729_619

private theorem n729_214 : Solves middleUp 17496 5151 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_457 : Solves middleUp 17496 10983 :=
  leaf [.U,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H] (by decide +kernel)

private theorem n729_700 : Solves middleUp 17496 16815 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n243_214 : Solves middleUp 5832 5151 :=
  split n729_214 n729_457 n729_700

private theorem n81_52 : Solves middleUp 1944 1263 :=
  split n243_52 n243_133 n243_214

private theorem n729_79 : Solves middleUp 17496 1911 :=
  leaf [.U,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_322 : Solves middleUp 17496 7743 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n2187_565 : Solves middleUp 52488 13575 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1294 : Solves middleUp 52488 31071 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.A,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2023 : Solves middleUp 52488 48567 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_565 : Solves middleUp 17496 13575 :=
  split n2187_565 n2187_1294 n2187_2023

private theorem n243_79 : Solves middleUp 5832 1911 :=
  split n729_79 n729_322 n729_565

private theorem n729_160 : Solves middleUp 17496 3855 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_403 : Solves middleUp 17496 9687 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_646 : Solves middleUp 52488 15519 :=
  leaf [.U,.O,.O,.E,.A,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1375 : Solves middleUp 52488 33015 :=
  leaf [.U,.O,.O,.E,.A,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2104 : Solves middleUp 52488 50511 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I] (by decide +kernel)

private theorem n729_646 : Solves middleUp 17496 15519 :=
  split n2187_646 n2187_1375 n2187_2104

private theorem n243_160 : Solves middleUp 5832 3855 :=
  split n729_160 n729_403 n729_646

private theorem n729_241 : Solves middleUp 17496 5799 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_484 : Solves middleUp 17496 11631 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_727 : Solves middleUp 17496 17463 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_241 : Solves middleUp 5832 5799 :=
  split n729_241 n729_484 n729_727

private theorem n81_79 : Solves middleUp 1944 1911 :=
  split n243_79 n243_160 n243_241

private theorem n27_25 : Solves middleUp 648 615 :=
  split n81_25 n81_52 n81_79

private theorem n9_7 : Solves middleUp 216 183 :=
  split n27_7 n27_16 n27_25

private theorem n3_1 : Solves middleUp 72 39 :=
  split n9_1 n9_4 n9_7

private theorem n81_2 : Solves middleUp 1944 63 :=
  leaf [.U,.E,.I,.A,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_29 : Solves middleUp 1944 711 :=
  leaf [.U,.E,.I,.A,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_56 : Solves middleUp 1944 1359 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n27_2 : Solves middleUp 648 63 :=
  split n81_2 n81_29 n81_56

private theorem n729_11 : Solves middleUp 17496 279 :=
  leaf [.U,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H] (by decide +kernel)

private theorem n729_254 : Solves middleUp 17496 6111 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H] (by decide +kernel)

private theorem n729_497 : Solves middleUp 17496 11943 :=
  leaf [.U,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_11 : Solves middleUp 5832 279 :=
  split n729_11 n729_254 n729_497

private theorem n729_92 : Solves middleUp 17496 2223 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_335 : Solves middleUp 17496 8055 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_578 : Solves middleUp 52488 13887 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1307 : Solves middleUp 52488 31383 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_2036 : Solves middleUp 52488 48879 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.E,.A,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_578 : Solves middleUp 17496 13887 :=
  split n2187_578 n2187_1307 n2187_2036

private theorem n243_92 : Solves middleUp 5832 2223 :=
  split n729_92 n729_335 n729_578

private theorem n2187_173 : Solves middleUp 52488 4167 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_902 : Solves middleUp 52488 21663 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_1631 : Solves middleUp 157464 39159 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_3818 : Solves middleUp 157464 91647 :=
  leaf [.U,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_6005 : Solves middleUp 157464 144135 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1631 : Solves middleUp 52488 39159 :=
  split n6561_1631 n6561_3818 n6561_6005

private theorem n729_173 : Solves middleUp 17496 4167 :=
  split n2187_173 n2187_902 n2187_1631

private theorem n729_416 : Solves middleUp 17496 9999 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.E,.A,.I,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_659 : Solves middleUp 17496 15831 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.E,.A,.I,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_173 : Solves middleUp 5832 4167 :=
  split n729_173 n729_416 n729_659

private theorem n81_11 : Solves middleUp 1944 279 :=
  split n243_11 n243_92 n243_173

private theorem n243_38 : Solves middleUp 5832 927 :=
  leaf [.U,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_119 : Solves middleUp 5832 2871 :=
  leaf [.U,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_200 : Solves middleUp 17496 4815 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_443 : Solves middleUp 17496 10647 :=
  leaf [.U,.O,.O,.E,.A,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_686 : Solves middleUp 17496 16479 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_200 : Solves middleUp 5832 4815 :=
  split n729_200 n729_443 n729_686

private theorem n81_38 : Solves middleUp 1944 927 :=
  split n243_38 n243_119 n243_200

private theorem n729_65 : Solves middleUp 17496 1575 :=
  leaf [.U,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_308 : Solves middleUp 17496 7407 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_551 : Solves middleUp 17496 13239 :=
  leaf [.U,.E,.E,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_65 : Solves middleUp 5832 1575 :=
  split n729_65 n729_308 n729_551

private theorem n729_146 : Solves middleUp 17496 3519 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_389 : Solves middleUp 17496 9351 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_632 : Solves middleUp 17496 15183 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.A,.I,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.A,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_146 : Solves middleUp 5832 3519 :=
  split n729_146 n729_389 n729_632

private theorem n729_227 : Solves middleUp 17496 5463 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.I,.I,.E,.I,.I] (by decide +kernel)

private theorem n2187_470 : Solves middleUp 52488 11295 :=
  leaf [.U,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1199 : Solves middleUp 52488 28791 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1928 : Solves middleUp 52488 46287 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_470 : Solves middleUp 17496 11295 :=
  split n2187_470 n2187_1199 n2187_1928

private theorem n729_713 : Solves middleUp 17496 17127 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_227 : Solves middleUp 5832 5463 :=
  split n729_227 n729_470 n729_713

private theorem n81_65 : Solves middleUp 1944 1575 :=
  split n243_65 n243_146 n243_227

private theorem n27_11 : Solves middleUp 648 279 :=
  split n81_11 n81_38 n81_65

private theorem n243_20 : Solves middleUp 5832 495 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n243_101 : Solves middleUp 5832 2439 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_182 : Solves middleUp 5832 4383 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n81_20 : Solves middleUp 1944 495 :=
  split n243_20 n243_101 n243_182

private theorem n729_47 : Solves middleUp 17496 1143 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n729_290 : Solves middleUp 17496 6975 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n729_533 : Solves middleUp 17496 12807 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_47 : Solves middleUp 5832 1143 :=
  split n729_47 n729_290 n729_533

private theorem n729_128 : Solves middleUp 17496 3087 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.O,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_371 : Solves middleUp 17496 8919 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.O,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_614 : Solves middleUp 52488 14751 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1343 : Solves middleUp 52488 32247 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2072 : Solves middleUp 52488 49743 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_614 : Solves middleUp 17496 14751 :=
  split n2187_614 n2187_1343 n2187_2072

private theorem n243_128 : Solves middleUp 5832 3087 :=
  split n729_128 n729_371 n729_614

private theorem n6561_209 : Solves middleUp 157464 5031 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_2396 : Solves middleUp 157464 57519 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_4583 : Solves middleUp 157464 110007 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n2187_209 : Solves middleUp 52488 5031 :=
  split n6561_209 n6561_2396 n6561_4583

private theorem n2187_938 : Solves middleUp 52488 22527 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1667 : Solves middleUp 52488 40023 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_209 : Solves middleUp 17496 5031 :=
  split n2187_209 n2187_938 n2187_1667

private theorem n2187_452 : Solves middleUp 52488 10863 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_1181 : Solves middleUp 52488 28359 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n2187_1910 : Solves middleUp 52488 45855 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_452 : Solves middleUp 17496 10863 :=
  split n2187_452 n2187_1181 n2187_1910

private theorem n6561_695 : Solves middleUp 157464 16695 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_2882 : Solves middleUp 157464 69183 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5069 : Solves middleUp 157464 121671 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.A,.O,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_695 : Solves middleUp 52488 16695 :=
  split n6561_695 n6561_2882 n6561_5069

private theorem n2187_1424 : Solves middleUp 52488 34191 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_2153 : Solves middleUp 52488 51687 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_695 : Solves middleUp 17496 16695 :=
  split n2187_695 n2187_1424 n2187_2153

private theorem n243_209 : Solves middleUp 5832 5031 :=
  split n729_209 n729_452 n729_695

private theorem n81_47 : Solves middleUp 1944 1143 :=
  split n243_47 n243_128 n243_209

private theorem n729_74 : Solves middleUp 17496 1791 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n729_317 : Solves middleUp 17496 7623 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n729_560 : Solves middleUp 17496 13455 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n243_74 : Solves middleUp 5832 1791 :=
  split n729_74 n729_317 n729_560

private theorem n2187_155 : Solves middleUp 52488 3735 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_884 : Solves middleUp 52488 21231 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1613 : Solves middleUp 52488 38727 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_155 : Solves middleUp 17496 3735 :=
  split n2187_155 n2187_884 n2187_1613

private theorem n2187_398 : Solves middleUp 52488 9567 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n19683_1127 : Solves middleUp 472392 27063 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n19683_7688 : Solves middleUp 472392 184527 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n19683_14249 : Solves middleUp 472392 341991 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_1127 : Solves middleUp 157464 27063 :=
  split n19683_1127 n19683_7688 n19683_14249

private theorem n6561_3314 : Solves middleUp 157464 79551 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5501 : Solves middleUp 157464 132039 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1127 : Solves middleUp 52488 27063 :=
  split n6561_1127 n6561_3314 n6561_5501

private theorem n6561_1856 : Solves middleUp 157464 44559 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n6561_4043 : Solves middleUp 157464 97047 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n6561_6230 : Solves middleUp 157464 149535 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n2187_1856 : Solves middleUp 52488 44559 :=
  split n6561_1856 n6561_4043 n6561_6230

private theorem n729_398 : Solves middleUp 17496 9567 :=
  split n2187_398 n2187_1127 n2187_1856

private theorem n2187_641 : Solves middleUp 52488 15399 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_1370 : Solves middleUp 157464 32895 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_3557 : Solves middleUp 157464 85383 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n6561_5744 : Solves middleUp 157464 137871 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n2187_1370 : Solves middleUp 52488 32895 :=
  split n6561_1370 n6561_3557 n6561_5744

private theorem n2187_2099 : Solves middleUp 52488 50391 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_641 : Solves middleUp 17496 15399 :=
  split n2187_641 n2187_1370 n2187_2099

private theorem n243_155 : Solves middleUp 5832 3735 :=
  split n729_155 n729_398 n729_641

private theorem n2187_236 : Solves middleUp 52488 5679 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.A,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.A,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_965 : Solves middleUp 52488 23175 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1694 : Solves middleUp 52488 40671 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.A,.H,.H,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_236 : Solves middleUp 17496 5679 :=
  split n2187_236 n2187_965 n2187_1694

private theorem n2187_479 : Solves middleUp 52488 11511 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1208 : Solves middleUp 52488 29007 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.I,.E,.I,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1937 : Solves middleUp 52488 46503 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_479 : Solves middleUp 17496 11511 :=
  split n2187_479 n2187_1208 n2187_1937

private theorem n2187_722 : Solves middleUp 52488 17343 :=
  leaf [.U,.E,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1451 : Solves middleUp 52488 34839 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n2187_2180 : Solves middleUp 52488 52335 :=
  leaf [.U,.E,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_722 : Solves middleUp 17496 17343 :=
  split n2187_722 n2187_1451 n2187_2180

private theorem n243_236 : Solves middleUp 5832 5679 :=
  split n729_236 n729_479 n729_722

private theorem n81_74 : Solves middleUp 1944 1791 :=
  split n243_74 n243_155 n243_236

private theorem n27_20 : Solves middleUp 648 495 :=
  split n81_20 n81_47 n81_74

private theorem n9_2 : Solves middleUp 216 63 :=
  split n27_2 n27_11 n27_20

private theorem n27_5 : Solves middleUp 648 135 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_14 : Solves middleUp 5832 351 :=
  leaf [.U,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_95 : Solves middleUp 5832 2295 :=
  leaf [.U,.O,.O,.E,.A,.E,.E,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_176 : Solves middleUp 5832 4239 :=
  leaf [.U,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_14 : Solves middleUp 1944 351 :=
  split n243_14 n243_95 n243_176

private theorem n81_41 : Solves middleUp 1944 999 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_68 : Solves middleUp 1944 1647 :=
  leaf [.U,.O,.O,.E,.A,.E,.E,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_14 : Solves middleUp 648 351 :=
  split n81_14 n81_41 n81_68

private theorem n243_23 : Solves middleUp 5832 567 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_104 : Solves middleUp 5832 2511 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_185 : Solves middleUp 5832 4455 :=
  leaf [.U,.O,.O,.E,.A,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_23 : Solves middleUp 1944 567 :=
  split n243_23 n243_104 n243_185

private theorem n81_50 : Solves middleUp 1944 1215 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_77 : Solves middleUp 5832 1863 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_158 : Solves middleUp 17496 3807 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_401 : Solves middleUp 17496 9639 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H] (by decide +kernel)

private theorem n729_644 : Solves middleUp 17496 15471 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_158 : Solves middleUp 5832 3807 :=
  split n729_158 n729_401 n729_644

private theorem n243_239 : Solves middleUp 5832 5751 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_77 : Solves middleUp 1944 1863 :=
  split n243_77 n243_158 n243_239

private theorem n27_23 : Solves middleUp 648 567 :=
  split n81_23 n81_50 n81_77

private theorem n9_5 : Solves middleUp 216 135 :=
  split n27_5 n27_14 n27_23

private theorem n243_8 : Solves middleUp 5832 207 :=
  leaf [.U,.O,.O,.E,.A,.E,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_89 : Solves middleUp 5832 2151 :=
  leaf [.U,.O,.O,.E,.A,.E,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_170 : Solves middleUp 52488 4095 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H] (by decide +kernel)

private theorem n2187_899 : Solves middleUp 52488 21591 :=
  leaf [.U,.O,.O,.E,.A,.E,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1628 : Solves middleUp 52488 39087 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H] (by decide +kernel)

private theorem n729_170 : Solves middleUp 17496 4095 :=
  split n2187_170 n2187_899 n2187_1628

private theorem n729_413 : Solves middleUp 17496 9927 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.A,.H] (by decide +kernel)

private theorem n729_656 : Solves middleUp 17496 15759 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.A,.H] (by decide +kernel)

private theorem n243_170 : Solves middleUp 5832 4095 :=
  split n729_170 n729_413 n729_656

private theorem n81_8 : Solves middleUp 1944 207 :=
  split n243_8 n243_89 n243_170

private theorem n81_35 : Solves middleUp 1944 855 :=
  leaf [.U,.O,.O,.E,.A,.E,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_62 : Solves middleUp 5832 1503 :=
  leaf [.U,.E,.I,.E,.I,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_143 : Solves middleUp 5832 3447 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_224 : Solves middleUp 5832 5391 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_62 : Solves middleUp 1944 1503 :=
  split n243_62 n243_143 n243_224

private theorem n27_8 : Solves middleUp 648 207 :=
  split n81_8 n81_35 n81_62

private theorem n243_17 : Solves middleUp 5832 423 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_98 : Solves middleUp 52488 2367 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_827 : Solves middleUp 157464 19863 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_3014 : Solves middleUp 157464 72351 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_5201 : Solves middleUp 157464 124839 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_827 : Solves middleUp 52488 19863 :=
  split n6561_827 n6561_3014 n6561_5201

private theorem n2187_1556 : Solves middleUp 52488 37359 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.H,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_98 : Solves middleUp 17496 2367 :=
  split n2187_98 n2187_827 n2187_1556

private theorem n729_341 : Solves middleUp 17496 8199 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_584 : Solves middleUp 17496 14031 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_98 : Solves middleUp 5832 2367 :=
  split n729_98 n729_341 n729_584

private theorem n243_179 : Solves middleUp 5832 4311 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_17 : Solves middleUp 1944 423 :=
  split n243_17 n243_98 n243_179

private theorem n729_44 : Solves middleUp 17496 1071 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_287 : Solves middleUp 17496 6903 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_530 : Solves middleUp 52488 12735 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1259 : Solves middleUp 52488 30231 :=
  leaf [.U,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1988 : Solves middleUp 52488 47727 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_530 : Solves middleUp 17496 12735 :=
  split n2187_530 n2187_1259 n2187_1988

private theorem n243_44 : Solves middleUp 5832 1071 :=
  split n729_44 n729_287 n729_530

private theorem n729_125 : Solves middleUp 17496 3015 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_368 : Solves middleUp 17496 8847 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_611 : Solves middleUp 17496 14679 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_125 : Solves middleUp 5832 3015 :=
  split n729_125 n729_368 n729_611

private theorem n2187_206 : Solves middleUp 52488 4959 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_935 : Solves middleUp 52488 22455 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1664 : Solves middleUp 52488 39951 :=
  leaf [.U,.E,.I,.E,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.O,.H,.H,.H,.H,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H] (by decide +kernel)

private theorem n729_206 : Solves middleUp 17496 4959 :=
  split n2187_206 n2187_935 n2187_1664

private theorem n6561_449 : Solves middleUp 157464 10791 :=
  leaf [.U,.E,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.I] (by decide +kernel)

private theorem n6561_2636 : Solves middleUp 157464 63279 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4823 : Solves middleUp 157464 115767 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_449 : Solves middleUp 52488 10791 :=
  split n6561_449 n6561_2636 n6561_4823

private theorem n2187_1178 : Solves middleUp 52488 28287 :=
  leaf [.U,.O,.O,.E,.A,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1907 : Solves middleUp 52488 45783 :=
  leaf [.U,.O,.O,.E,.A,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_449 : Solves middleUp 17496 10791 :=
  split n2187_449 n2187_1178 n2187_1907

private theorem n2187_692 : Solves middleUp 52488 16623 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1421 : Solves middleUp 52488 34119 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_2150 : Solves middleUp 157464 51615 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_4337 : Solves middleUp 157464 104103 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_6524 : Solves middleUp 157464 156591 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2150 : Solves middleUp 52488 51615 :=
  split n6561_2150 n6561_4337 n6561_6524

private theorem n729_692 : Solves middleUp 17496 16623 :=
  split n2187_692 n2187_1421 n2187_2150

private theorem n243_206 : Solves middleUp 5832 4959 :=
  split n729_206 n729_449 n729_692

private theorem n81_44 : Solves middleUp 1944 1071 :=
  split n243_44 n243_125 n243_206

private theorem n729_71 : Solves middleUp 17496 1719 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.E,.I,.I,.I,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_314 : Solves middleUp 52488 7551 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1043 : Solves middleUp 52488 25047 :=
  leaf [.U,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1772 : Solves middleUp 52488 42543 :=
  leaf [.U,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_314 : Solves middleUp 17496 7551 :=
  split n2187_314 n2187_1043 n2187_1772

private theorem n6561_557 : Solves middleUp 157464 13383 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_2744 : Solves middleUp 157464 65871 :=
  leaf [.U,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.E,.E,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n6561_4931 : Solves middleUp 157464 118359 :=
  leaf [.U,.O,.O,.E,.A,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.A,.I,.E,.E,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_557 : Solves middleUp 52488 13383 :=
  split n6561_557 n6561_2744 n6561_4931

private theorem n2187_1286 : Solves middleUp 52488 30879 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2015 : Solves middleUp 52488 48375 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_557 : Solves middleUp 17496 13383 :=
  split n2187_557 n2187_1286 n2187_2015

private theorem n243_71 : Solves middleUp 5832 1719 :=
  split n729_71 n729_314 n729_557

private theorem n2187_152 : Solves middleUp 52488 3663 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_881 : Solves middleUp 52488 21159 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_1610 : Solves middleUp 157464 38655 :=
  leaf [.U,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n6561_3797 : Solves middleUp 157464 91143 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n6561_5984 : Solves middleUp 157464 143631 :=
  leaf [.U,.E,.I,.E,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1610 : Solves middleUp 52488 38655 :=
  split n6561_1610 n6561_3797 n6561_5984

private theorem n729_152 : Solves middleUp 17496 3663 :=
  split n2187_152 n2187_881 n2187_1610

private theorem n2187_395 : Solves middleUp 52488 9495 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1124 : Solves middleUp 52488 26991 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1853 : Solves middleUp 52488 44487 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_395 : Solves middleUp 17496 9495 :=
  split n2187_395 n2187_1124 n2187_1853

private theorem n2187_638 : Solves middleUp 52488 15327 :=
  leaf [.U,.E,.I,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1367 : Solves middleUp 52488 32823 :=
  leaf [.U,.E,.I,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_2096 : Solves middleUp 52488 50319 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_638 : Solves middleUp 17496 15327 :=
  split n2187_638 n2187_1367 n2187_2096

private theorem n243_152 : Solves middleUp 5832 3663 :=
  split n729_152 n729_395 n729_638

private theorem n729_233 : Solves middleUp 17496 5607 :=
  leaf [.U,.E,.I,.E,.I,.I,.A,.H,.H] (by decide +kernel)

private theorem n2187_476 : Solves middleUp 52488 11439 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1205 : Solves middleUp 52488 28935 :=
  leaf [.U,.E,.I,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1934 : Solves middleUp 52488 46431 :=
  leaf [.U,.E,.I,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_476 : Solves middleUp 17496 11439 :=
  split n2187_476 n2187_1205 n2187_1934

private theorem n729_719 : Solves middleUp 17496 17271 :=
  leaf [.U,.E,.I,.E,.I,.I,.A,.H,.H] (by decide +kernel)

private theorem n243_233 : Solves middleUp 5832 5607 :=
  split n729_233 n729_476 n729_719

private theorem n81_71 : Solves middleUp 1944 1719 :=
  split n243_71 n243_152 n243_233

private theorem n27_17 : Solves middleUp 648 423 :=
  split n81_17 n81_44 n81_71

private theorem n243_26 : Solves middleUp 5832 639 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_107 : Solves middleUp 5832 2583 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H] (by decide +kernel)

private theorem n243_188 : Solves middleUp 5832 4527 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_26 : Solves middleUp 1944 639 :=
  split n243_26 n243_107 n243_188

private theorem n729_53 : Solves middleUp 17496 1287 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_296 : Solves middleUp 17496 7119 :=
  leaf [.U,.O,.O,.E,.A,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_539 : Solves middleUp 17496 12951 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_53 : Solves middleUp 5832 1287 :=
  split n729_53 n729_296 n729_539

private theorem n729_134 : Solves middleUp 17496 3231 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_377 : Solves middleUp 52488 9063 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1106 : Solves middleUp 52488 26559 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.I,.A,.H,.H,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1835 : Solves middleUp 52488 44055 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_377 : Solves middleUp 17496 9063 :=
  split n2187_377 n2187_1106 n2187_1835

private theorem n729_620 : Solves middleUp 17496 14895 :=
  leaf [.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_134 : Solves middleUp 5832 3231 :=
  split n729_134 n729_377 n729_620

private theorem n729_215 : Solves middleUp 17496 5175 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_458 : Solves middleUp 17496 11007 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_701 : Solves middleUp 52488 16839 :=
  leaf [.U,.E,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_1430 : Solves middleUp 52488 34335 :=
  leaf [.U,.E,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_2159 : Solves middleUp 52488 51831 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.A,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_701 : Solves middleUp 17496 16839 :=
  split n2187_701 n2187_1430 n2187_2159

private theorem n243_215 : Solves middleUp 5832 5175 :=
  split n729_215 n729_458 n729_701

private theorem n81_53 : Solves middleUp 1944 1287 :=
  split n243_53 n243_134 n243_215

private theorem n2187_80 : Solves middleUp 52488 1935 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_809 : Solves middleUp 52488 19431 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1538 : Solves middleUp 52488 36927 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_80 : Solves middleUp 17496 1935 :=
  split n2187_80 n2187_809 n2187_1538

private theorem n2187_323 : Solves middleUp 52488 7767 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n2187_1052 : Solves middleUp 52488 25263 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1781 : Solves middleUp 52488 42759 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_323 : Solves middleUp 17496 7767 :=
  split n2187_323 n2187_1052 n2187_1781

private theorem n6561_566 : Solves middleUp 157464 13599 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_2753 : Solves middleUp 157464 66087 :=
  leaf [.U,.O,.O,.E,.A,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n6561_4940 : Solves middleUp 157464 118575 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_566 : Solves middleUp 52488 13599 :=
  split n6561_566 n6561_2753 n6561_4940

private theorem n2187_1295 : Solves middleUp 52488 31095 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2024 : Solves middleUp 52488 48591 :=
  leaf [.U,.O,.O,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_566 : Solves middleUp 17496 13599 :=
  split n2187_566 n2187_1295 n2187_2024

private theorem n243_80 : Solves middleUp 5832 1935 :=
  split n729_80 n729_323 n729_566

private theorem n729_161 : Solves middleUp 17496 3879 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n729_404 : Solves middleUp 17496 9711 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_647 : Solves middleUp 17496 15543 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_161 : Solves middleUp 5832 3879 :=
  split n729_161 n729_404 n729_647

private theorem n729_242 : Solves middleUp 17496 5823 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_485 : Solves middleUp 17496 11655 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_728 : Solves middleUp 17496 17487 :=
  leaf [.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_242 : Solves middleUp 5832 5823 :=
  split n729_242 n729_485 n729_728

private theorem n81_80 : Solves middleUp 1944 1935 :=
  split n243_80 n243_161 n243_242

private theorem n27_26 : Solves middleUp 648 639 :=
  split n81_26 n81_53 n81_80

private theorem n9_8 : Solves middleUp 216 207 :=
  split n27_8 n27_17 n27_26

private theorem n3_2 : Solves middleUp 72 63 :=
  split n9_2 n9_5 n9_8

theorem solved : Solves middleUp 24 15 :=
  split n3_0 n3_1 n3_2

#print axioms solved
end MiddleUp15

namespace MiddleUp27

private theorem n81_0 : Solves middleUp 7776 27 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_27 : Solves middleUp 7776 2619 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_54 : Solves middleUp 23328 5211 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_135 : Solves middleUp 23328 12987 :=
  leaf [.U,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_216 : Solves middleUp 23328 20763 :=
  leaf [.U,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_54 : Solves middleUp 7776 5211 :=
  split n243_54 n243_135 n243_216

private theorem n27_0 : Solves middleUp 2592 27 :=
  split n81_0 n81_27 n81_54

private theorem n27_9 : Solves middleUp 2592 891 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_18 : Solves middleUp 2592 1755 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n9_0 : Solves middleUp 864 27 :=
  split n27_0 n27_9 n27_18

private theorem n81_3 : Solves middleUp 7776 315 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_30 : Solves middleUp 7776 2907 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_57 : Solves middleUp 23328 5499 :=
  leaf [.U,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H] (by decide +kernel)

private theorem n243_138 : Solves middleUp 23328 13275 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_219 : Solves middleUp 23328 21051 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H] (by decide +kernel)

private theorem n81_57 : Solves middleUp 7776 5499 :=
  split n243_57 n243_138 n243_219

private theorem n27_3 : Solves middleUp 2592 315 :=
  split n81_3 n81_30 n81_57

private theorem n81_12 : Solves middleUp 7776 1179 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_39 : Solves middleUp 7776 3771 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_66 : Solves middleUp 7776 6363 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_12 : Solves middleUp 2592 1179 :=
  split n81_12 n81_39 n81_66

private theorem n729_21 : Solves middleUp 69984 2043 :=
  leaf [.U,.O,.O,.E,.A,.E,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.E,.A,.I,.E,.E,.I,.A,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.E,.A,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_264 : Solves middleUp 69984 25371 :=
  leaf [.U,.O,.O,.E,.A,.E,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.O,.O,.H,.H,.O,.E,.A,.I,.E,.E,.I,.A,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.E,.A,.E,.E,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_507 : Solves middleUp 209952 48699 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1236 : Solves middleUp 209952 118683 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.I,.I,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H] (by decide +kernel)

private theorem n2187_1965 : Solves middleUp 209952 188667 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_507 : Solves middleUp 69984 48699 :=
  split n2187_507 n2187_1236 n2187_1965

private theorem n243_21 : Solves middleUp 23328 2043 :=
  split n729_21 n729_264 n729_507

private theorem n729_102 : Solves middleUp 69984 9819 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_345 : Solves middleUp 69984 33147 :=
  leaf [.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_588 : Solves middleUp 69984 56475 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_102 : Solves middleUp 23328 9819 :=
  split n729_102 n729_345 n729_588

private theorem n729_183 : Solves middleUp 69984 17595 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_426 : Solves middleUp 69984 40923 :=
  leaf [.U,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_669 : Solves middleUp 69984 64251 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_183 : Solves middleUp 23328 17595 :=
  split n729_183 n729_426 n729_669

private theorem n81_21 : Solves middleUp 7776 2043 :=
  split n243_21 n243_102 n243_183

private theorem n243_48 : Solves middleUp 23328 4635 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_129 : Solves middleUp 23328 12411 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_210 : Solves middleUp 23328 20187 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_48 : Solves middleUp 7776 4635 :=
  split n243_48 n243_129 n243_210

private theorem n243_75 : Solves middleUp 23328 7227 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_156 : Solves middleUp 23328 15003 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_237 : Solves middleUp 69984 22779 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_480 : Solves middleUp 209952 46107 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.E,.E,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1209 : Solves middleUp 209952 116091 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1938 : Solves middleUp 209952 186075 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_480 : Solves middleUp 69984 46107 :=
  split n2187_480 n2187_1209 n2187_1938

private theorem n729_723 : Solves middleUp 69984 69435 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_237 : Solves middleUp 23328 22779 :=
  split n729_237 n729_480 n729_723

private theorem n81_75 : Solves middleUp 7776 7227 :=
  split n243_75 n243_156 n243_237

private theorem n27_21 : Solves middleUp 2592 2043 :=
  split n81_21 n81_48 n81_75

private theorem n9_3 : Solves middleUp 864 315 :=
  split n27_3 n27_12 n27_21

private theorem n27_6 : Solves middleUp 2592 603 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n27_15 : Solves middleUp 2592 1467 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_24 : Solves middleUp 7776 2331 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_51 : Solves middleUp 7776 4923 :=
  leaf [.U,.E,.I,.A,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_78 : Solves middleUp 7776 7515 :=
  leaf [.U,.E,.I,.A,.H,.O,.H,.H] (by decide +kernel)

private theorem n27_24 : Solves middleUp 2592 2331 :=
  split n81_24 n81_51 n81_78

private theorem n9_6 : Solves middleUp 864 603 :=
  split n27_6 n27_15 n27_24

private theorem n3_0 : Solves middleUp 288 27 :=
  split n9_0 n9_3 n9_6

private theorem n81_1 : Solves middleUp 7776 123 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.O,.E,.A,.I,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H] (by decide +kernel)

private theorem n81_28 : Solves middleUp 7776 2715 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H] (by decide +kernel)

private theorem n81_55 : Solves middleUp 7776 5307 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n27_1 : Solves middleUp 2592 123 :=
  split n81_1 n81_28 n81_55

private theorem n81_10 : Solves middleUp 7776 987 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_37 : Solves middleUp 23328 3579 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_118 : Solves middleUp 69984 11355 :=
  leaf [.U,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.O,.H,.H,.O,.E,.A,.I,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_361 : Solves middleUp 69984 34683 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_604 : Solves middleUp 69984 58011 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_118 : Solves middleUp 23328 11355 :=
  split n729_118 n729_361 n729_604

private theorem n243_199 : Solves middleUp 23328 19131 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_37 : Solves middleUp 7776 3579 :=
  split n243_37 n243_118 n243_199

private theorem n243_64 : Solves middleUp 23328 6171 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_145 : Solves middleUp 23328 13947 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_226 : Solves middleUp 23328 21723 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.I,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_64 : Solves middleUp 7776 6171 :=
  split n243_64 n243_145 n243_226

private theorem n27_10 : Solves middleUp 2592 987 :=
  split n81_10 n81_37 n81_64

private theorem n729_19 : Solves middleUp 69984 1851 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_262 : Solves middleUp 69984 25179 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_505 : Solves middleUp 69984 48507 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_19 : Solves middleUp 23328 1851 :=
  split n729_19 n729_262 n729_505

private theorem n243_100 : Solves middleUp 23328 9627 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_181 : Solves middleUp 23328 17403 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_19 : Solves middleUp 7776 1851 :=
  split n243_19 n243_100 n243_181

private theorem n729_46 : Solves middleUp 69984 4443 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.I] (by decide +kernel)

private theorem n729_289 : Solves middleUp 69984 27771 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_532 : Solves middleUp 69984 51099 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_46 : Solves middleUp 23328 4443 :=
  split n729_46 n729_289 n729_532

private theorem n243_127 : Solves middleUp 23328 12219 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n243_208 : Solves middleUp 23328 19995 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.I,.I] (by decide +kernel)

private theorem n81_46 : Solves middleUp 7776 4443 :=
  split n243_46 n243_127 n243_208

private theorem n729_73 : Solves middleUp 69984 7035 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_316 : Solves middleUp 69984 30363 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_559 : Solves middleUp 69984 53691 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_73 : Solves middleUp 23328 7035 :=
  split n729_73 n729_316 n729_559

private theorem n243_154 : Solves middleUp 23328 14811 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_235 : Solves middleUp 23328 22587 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_73 : Solves middleUp 7776 7035 :=
  split n243_73 n243_154 n243_235

private theorem n27_19 : Solves middleUp 2592 1851 :=
  split n81_19 n81_46 n81_73

private theorem n9_1 : Solves middleUp 864 123 :=
  split n27_1 n27_10 n27_19

private theorem n81_4 : Solves middleUp 7776 411 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.E,.E,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_31 : Solves middleUp 23328 3003 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_112 : Solves middleUp 23328 10779 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.I,.E,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_193 : Solves middleUp 23328 18555 :=
  leaf [.U,.E,.I,.I,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n81_31 : Solves middleUp 7776 3003 :=
  split n243_31 n243_112 n243_193

private theorem n81_58 : Solves middleUp 7776 5595 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_4 : Solves middleUp 2592 411 :=
  split n81_4 n81_31 n81_58

private theorem n27_13 : Solves middleUp 2592 1275 :=
  leaf [.U,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n27_22 : Solves middleUp 2592 2139 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n9_4 : Solves middleUp 864 411 :=
  split n27_4 n27_13 n27_22

private theorem n81_7 : Solves middleUp 7776 699 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_34 : Solves middleUp 7776 3291 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_61 : Solves middleUp 23328 5883 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_142 : Solves middleUp 23328 13659 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_223 : Solves middleUp 69984 21435 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.O,.O,.O,.O,.H,.H,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_466 : Solves middleUp 69984 44763 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.I,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_709 : Solves middleUp 69984 68091 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.I,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_223 : Solves middleUp 23328 21435 :=
  split n729_223 n729_466 n729_709

private theorem n81_61 : Solves middleUp 7776 5883 :=
  split n243_61 n243_142 n243_223

private theorem n27_7 : Solves middleUp 2592 699 :=
  split n81_7 n81_34 n81_61

private theorem n243_16 : Solves middleUp 23328 1563 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_97 : Solves middleUp 23328 9339 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_178 : Solves middleUp 23328 17115 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_16 : Solves middleUp 7776 1563 :=
  split n243_16 n243_97 n243_178

private theorem n81_43 : Solves middleUp 7776 4155 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_70 : Solves middleUp 7776 6747 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_16 : Solves middleUp 2592 1563 :=
  split n81_16 n81_43 n81_70

private theorem n243_25 : Solves middleUp 23328 2427 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.H,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_106 : Solves middleUp 69984 10203 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.I,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.O,.O,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.I,.E,.E,.E,.I,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_349 : Solves middleUp 69984 33531 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n729_592 : Solves middleUp 69984 56859 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_106 : Solves middleUp 23328 10203 :=
  split n729_106 n729_349 n729_592

private theorem n243_187 : Solves middleUp 23328 17979 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.H,.O,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_25 : Solves middleUp 7776 2427 :=
  split n243_25 n243_106 n243_187

private theorem n243_52 : Solves middleUp 23328 5019 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_133 : Solves middleUp 69984 12795 :=
  leaf [.U,.E,.I,.I,.E,.E,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_376 : Solves middleUp 69984 36123 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.O,.O,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_619 : Solves middleUp 69984 59451 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.O,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.E,.A,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_133 : Solves middleUp 23328 12795 :=
  split n729_133 n729_376 n729_619

private theorem n243_214 : Solves middleUp 23328 20571 :=
  leaf [.U,.E,.I,.I,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n81_52 : Solves middleUp 7776 5019 :=
  split n243_52 n243_133 n243_214

private theorem n729_79 : Solves middleUp 69984 7611 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.O,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_322 : Solves middleUp 69984 30939 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_565 : Solves middleUp 69984 54267 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_79 : Solves middleUp 23328 7611 :=
  split n729_79 n729_322 n729_565

private theorem n729_160 : Solves middleUp 69984 15387 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_403 : Solves middleUp 69984 38715 :=
  leaf [.U,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_646 : Solves middleUp 69984 62043 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_160 : Solves middleUp 23328 15387 :=
  split n729_160 n729_403 n729_646

private theorem n729_241 : Solves middleUp 69984 23163 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.A,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_484 : Solves middleUp 69984 46491 :=
  leaf [.U,.O,.O,.O,.E,.E,.E,.E,.I,.A,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_727 : Solves middleUp 69984 69819 :=
  leaf [.O,.E,.E,.I,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.A,.H,.O,.O,.O,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_241 : Solves middleUp 23328 23163 :=
  split n729_241 n729_484 n729_727

private theorem n81_79 : Solves middleUp 7776 7611 :=
  split n243_79 n243_160 n243_241

private theorem n27_25 : Solves middleUp 2592 2427 :=
  split n81_25 n81_52 n81_79

private theorem n9_7 : Solves middleUp 864 699 :=
  split n27_7 n27_16 n27_25

private theorem n3_1 : Solves middleUp 288 123 :=
  split n9_1 n9_4 n9_7

private theorem n27_2 : Solves middleUp 2592 219 :=
  leaf [.U,.A,.H,.H] (by decide +kernel)

private theorem n81_11 : Solves middleUp 7776 1083 :=
  leaf [.U,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_38 : Solves middleUp 7776 3675 :=
  leaf [.U,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_65 : Solves middleUp 7776 6267 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n27_11 : Solves middleUp 2592 1083 :=
  split n81_11 n81_38 n81_65

private theorem n27_20 : Solves middleUp 2592 1947 :=
  leaf [.U,.A,.H,.H] (by decide +kernel)

private theorem n9_2 : Solves middleUp 864 219 :=
  split n27_2 n27_11 n27_20

private theorem n81_5 : Solves middleUp 7776 507 :=
  leaf [.U,.O,.E,.E,.I,.I,.A,.H,.H,.I] (by decide +kernel)

private theorem n81_32 : Solves middleUp 7776 3099 :=
  leaf [.U,.O,.E,.E,.I,.I,.A,.H,.H,.I] (by decide +kernel)

private theorem n243_59 : Solves middleUp 23328 5691 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_140 : Solves middleUp 23328 13467 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.A,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_221 : Solves middleUp 23328 21243 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.A,.H,.O,.H,.H,.O,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_59 : Solves middleUp 7776 5691 :=
  split n243_59 n243_140 n243_221

private theorem n27_5 : Solves middleUp 2592 507 :=
  split n81_5 n81_32 n81_59

private theorem n27_14 : Solves middleUp 2592 1371 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_23 : Solves middleUp 7776 2235 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.A,.O,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_50 : Solves middleUp 7776 4827 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.E,.E,.I,.I,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.O,.H,.H,.H,.H,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.A,.O,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_77 : Solves middleUp 23328 7419 :=
  leaf [.O,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_158 : Solves middleUp 23328 15195 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n243_239 : Solves middleUp 23328 22971 :=
  leaf [.U,.O,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I] (by decide +kernel)

private theorem n81_77 : Solves middleUp 7776 7419 :=
  split n243_77 n243_158 n243_239

private theorem n27_23 : Solves middleUp 2592 2235 :=
  split n81_23 n81_50 n81_77

private theorem n9_5 : Solves middleUp 864 507 :=
  split n27_5 n27_14 n27_23

private theorem n81_8 : Solves middleUp 7776 795 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_35 : Solves middleUp 7776 3387 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_62 : Solves middleUp 7776 5979 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n27_8 : Solves middleUp 2592 795 :=
  split n81_8 n81_35 n81_62

private theorem n243_17 : Solves middleUp 23328 1659 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I] (by decide +kernel)

private theorem n243_98 : Solves middleUp 23328 9435 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_179 : Solves middleUp 23328 17211 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_17 : Solves middleUp 7776 1659 :=
  split n243_17 n243_98 n243_179

private theorem n243_44 : Solves middleUp 23328 4251 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.O,.O,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n2187_125 : Solves middleUp 209952 12027 :=
  leaf [.O,.E,.E,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_854 : Solves middleUp 209952 82011 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1583 : Solves middleUp 209952 151995 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_125 : Solves middleUp 69984 12027 :=
  split n2187_125 n2187_854 n2187_1583

private theorem n2187_368 : Solves middleUp 209952 35355 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.E,.E,.I,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1097 : Solves middleUp 209952 105339 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.H,.O,.E,.E,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.H,.H,.O,.O,.O,.H,.H,.I,.E,.I,.I,.I,.E,.I,.I,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.I,.A,.H,.H] (by decide +kernel)

private theorem n2187_1826 : Solves middleUp 209952 175323 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.O,.O,.O,.H,.H,.I,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.I,.E,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n729_368 : Solves middleUp 69984 35355 :=
  split n2187_368 n2187_1097 n2187_1826

private theorem n2187_611 : Solves middleUp 209952 58683 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1340 : Solves middleUp 209952 128667 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_2069 : Solves middleUp 209952 198651 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_611 : Solves middleUp 69984 58683 :=
  split n2187_611 n2187_1340 n2187_2069

private theorem n243_125 : Solves middleUp 23328 12027 :=
  split n729_125 n729_368 n729_611

private theorem n2187_206 : Solves middleUp 209952 19803 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_935 : Solves middleUp 209952 89787 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.O,.O,.H,.H,.H,.O,.O,.H,.H,.I,.A,.H,.H,.I,.E,.E,.E,.I,.I,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.I,.I,.I] (by decide +kernel)

private theorem n2187_1664 : Solves middleUp 209952 159771 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.E,.I,.I,.E,.I,.I,.A,.H,.H,.O,.O,.O,.O,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_206 : Solves middleUp 69984 19803 :=
  split n2187_206 n2187_935 n2187_1664

private theorem n2187_449 : Solves middleUp 209952 43131 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1178 : Solves middleUp 209952 113115 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1907 : Solves middleUp 209952 183099 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_449 : Solves middleUp 69984 43131 :=
  split n2187_449 n2187_1178 n2187_1907

private theorem n2187_692 : Solves middleUp 209952 66459 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1421 : Solves middleUp 209952 136443 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_2150 : Solves middleUp 209952 206427 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.I,.I,.I,.I] (by decide +kernel)

private theorem n729_692 : Solves middleUp 69984 66459 :=
  split n2187_692 n2187_1421 n2187_2150

private theorem n243_206 : Solves middleUp 23328 19803 :=
  split n729_206 n729_449 n729_692

private theorem n81_44 : Solves middleUp 7776 4251 :=
  split n243_44 n243_125 n243_206

private theorem n729_71 : Solves middleUp 69984 6843 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.H,.O,.O,.E,.A,.O,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_314 : Solves middleUp 209952 30171 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n2187_1043 : Solves middleUp 209952 100155 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.I,.I,.E,.I,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n2187_1772 : Solves middleUp 209952 170139 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_314 : Solves middleUp 69984 30171 :=
  split n2187_314 n2187_1043 n2187_1772

private theorem n729_557 : Solves middleUp 69984 53499 :=
  leaf [.U,.O,.O,.E,.A,.O,.O,.E,.E,.E,.E,.I,.E,.E,.E,.I,.E,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.H,.O,.O,.E,.A,.O,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.I,.E,.E,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_71 : Solves middleUp 23328 6843 :=
  split n729_71 n729_314 n729_557

private theorem n243_152 : Solves middleUp 23328 14619 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_233 : Solves middleUp 23328 22395 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_71 : Solves middleUp 7776 6843 :=
  split n243_71 n243_152 n243_233

private theorem n27_17 : Solves middleUp 2592 1659 :=
  split n81_17 n81_44 n81_71

private theorem n243_26 : Solves middleUp 23328 2523 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.O,.H,.H,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_107 : Solves middleUp 23328 10299 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.A,.H,.H] (by decide +kernel)

private theorem n243_188 : Solves middleUp 23328 18075 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.A,.H,.H] (by decide +kernel)

private theorem n81_26 : Solves middleUp 7776 2523 :=
  split n243_26 n243_107 n243_188

private theorem n243_53 : Solves middleUp 23328 5115 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_134 : Solves middleUp 69984 12891 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_377 : Solves middleUp 69984 36219 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.I,.E,.I,.I,.E,.I,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_620 : Solves middleUp 69984 59547 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_134 : Solves middleUp 23328 12891 :=
  split n729_134 n729_377 n729_620

private theorem n243_215 : Solves middleUp 23328 20667 :=
  leaf [.O,.E,.E,.I,.E,.I,.E,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_53 : Solves middleUp 7776 5115 :=
  split n243_53 n243_134 n243_215

private theorem n243_80 : Solves middleUp 23328 7707 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.O,.O,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_161 : Solves middleUp 23328 15483 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_242 : Solves middleUp 23328 23259 :=
  leaf [.O,.E,.E,.I,.E,.I,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_80 : Solves middleUp 7776 7707 :=
  split n243_80 n243_161 n243_242

private theorem n27_26 : Solves middleUp 2592 2523 :=
  split n81_26 n81_53 n81_80

private theorem n9_8 : Solves middleUp 864 795 :=
  split n27_8 n27_17 n27_26

private theorem n3_2 : Solves middleUp 288 219 :=
  split n9_2 n9_5 n9_8

theorem solved : Solves middleUp 96 27 :=
  split n3_0 n3_1 n3_2

#print axioms solved
end MiddleUp27

namespace MiddleUp91

private theorem n27_0 : Solves middleUp 2592 91 :=
  leaf [.E,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n81_9 : Solves middleUp 7776 955 :=
  leaf [.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_36 : Solves middleUp 7776 3547 :=
  leaf [.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_63 : Solves middleUp 7776 6139 :=
  leaf [.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n27_9 : Solves middleUp 2592 955 :=
  split n81_9 n81_36 n81_63

private theorem n243_18 : Solves middleUp 23328 1819 :=
  leaf [.U,.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_99 : Solves middleUp 23328 9595 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.I,.E,.E,.I,.A,.H,.O,.E,.E,.I,.E,.A,.O,.O,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_180 : Solves middleUp 23328 17371 :=
  leaf [.E,.I,.E,.I,.I,.E,.I,.I,.I] (by decide +kernel)

private theorem n81_18 : Solves middleUp 7776 1819 :=
  split n243_18 n243_99 n243_180

private theorem n81_45 : Solves middleUp 7776 4411 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_72 : Solves middleUp 7776 7003 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n27_18 : Solves middleUp 2592 1819 :=
  split n81_18 n81_45 n81_72

private theorem n9_0 : Solves middleUp 864 91 :=
  split n27_0 n27_9 n27_18

private theorem n81_3 : Solves middleUp 7776 379 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_30 : Solves middleUp 7776 2971 :=
  leaf [.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_57 : Solves middleUp 7776 5563 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.I,.E,.I,.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.O,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_3 : Solves middleUp 2592 379 :=
  split n81_3 n81_30 n81_57

private theorem n81_12 : Solves middleUp 7776 1243 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.H] (by decide +kernel)

private theorem n81_39 : Solves middleUp 7776 3835 :=
  leaf [.U,.O,.E,.E,.E,.E,.I,.I,.E,.A,.O,.O,.O,.H,.O,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.E,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.H] (by decide +kernel)

private theorem n243_66 : Solves middleUp 23328 6427 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_147 : Solves middleUp 23328 14203 :=
  leaf [.E,.I,.E,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.O,.H,.H,.H,.A,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_228 : Solves middleUp 23328 21979 :=
  leaf [.E,.I,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.H,.O,.H,.O,.H,.O,.E,.E,.I,.E,.E,.I,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_66 : Solves middleUp 7776 6427 :=
  split n243_66 n243_147 n243_228

private theorem n27_12 : Solves middleUp 2592 1243 :=
  split n81_12 n81_39 n81_66

private theorem n243_21 : Solves middleUp 23328 2107 :=
  leaf [.U,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.I,.A,.H,.O,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_102 : Solves middleUp 23328 9883 :=
  leaf [.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_183 : Solves middleUp 23328 17659 :=
  leaf [.E,.I,.E,.I,.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_21 : Solves middleUp 7776 2107 :=
  split n243_21 n243_102 n243_183

private theorem n81_48 : Solves middleUp 7776 4699 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.I,.E,.E,.E,.I,.I,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.H] (by decide +kernel)

private theorem n81_75 : Solves middleUp 7776 7291 :=
  leaf [.O,.E,.E,.E,.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.O,.H,.O,.O,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.O,.H,.H,.H,.A,.H,.O,.E,.E,.I,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H] (by decide +kernel)

private theorem n27_21 : Solves middleUp 2592 2107 :=
  split n81_21 n81_48 n81_75

private theorem n9_3 : Solves middleUp 864 379 :=
  split n27_3 n27_12 n27_21

private theorem n27_6 : Solves middleUp 2592 667 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n27_15 : Solves middleUp 2592 1531 :=
  leaf [.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n27_24 : Solves middleUp 2592 2395 :=
  leaf [.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n9_6 : Solves middleUp 864 667 :=
  split n27_6 n27_15 n27_24

private theorem n3_0 : Solves middleUp 288 91 :=
  split n9_0 n9_3 n9_6

private theorem n243_1 : Solves middleUp 23328 187 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_82 : Solves middleUp 23328 7963 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.I,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n243_163 : Solves middleUp 23328 15739 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.A,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_1 : Solves middleUp 7776 187 :=
  split n243_1 n243_82 n243_163

private theorem n81_28 : Solves middleUp 7776 2779 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n81_55 : Solves middleUp 7776 5371 :=
  leaf [.O,.O,.H,.U,.O,.O,.O,.E,.E,.E,.E,.E,.E,.I,.I,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H] (by decide +kernel)

private theorem n27_1 : Solves middleUp 2592 187 :=
  split n81_1 n81_28 n81_55

private theorem n243_10 : Solves middleUp 23328 1051 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n729_91 : Solves middleUp 69984 8827 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_334 : Solves middleUp 69984 32155 :=
  leaf [.E,.I,.U,.E,.E,.E,.E,.E,.I,.E,.I,.A,.H,.O,.H,.O,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n729_577 : Solves middleUp 69984 55483 :=
  leaf [.O,.O,.H,.U,.O,.E,.E,.I,.E,.E,.E,.I,.E,.E,.I,.E,.E,.I,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_91 : Solves middleUp 23328 8827 :=
  split n729_91 n729_334 n729_577

private theorem n243_172 : Solves middleUp 23328 16603 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.A,.O,.H,.O,.O,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_10 : Solves middleUp 7776 1051 :=
  split n243_10 n243_91 n243_172

private theorem n81_37 : Solves middleUp 7776 3643 :=
  leaf [.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_64 : Solves middleUp 7776 6235 :=
  leaf [.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.E,.E,.I,.I,.A,.H,.H,.O,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_10 : Solves middleUp 2592 1051 :=
  split n81_10 n81_37 n81_64

private theorem n81_19 : Solves middleUp 7776 1915 :=
  leaf [.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_46 : Solves middleUp 7776 4507 :=
  leaf [.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.O,.E,.E,.E,.E,.E,.E,.I,.I,.I,.E,.E,.I,.I,.A,.H,.H,.O,.H,.H,.H,.H,.O,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_73 : Solves middleUp 23328 7099 :=
  leaf [.E,.I,.U,.O,.E,.E,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.E,.E,.E,.A,.O,.H,.O,.O,.H,.H,.O,.H,.H,.H,.O,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n243_154 : Solves middleUp 23328 14875 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_235 : Solves middleUp 23328 22651 :=
  leaf [.E,.I,.U,.E,.I,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.O,.H,.H,.I,.A,.H,.O,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n81_73 : Solves middleUp 7776 7099 :=
  split n243_73 n243_154 n243_235

private theorem n27_19 : Solves middleUp 2592 1915 :=
  split n81_19 n81_46 n81_73

private theorem n9_1 : Solves middleUp 864 187 :=
  split n27_1 n27_10 n27_19

private theorem n81_4 : Solves middleUp 7776 475 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_31 : Solves middleUp 7776 3067 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n243_58 : Solves middleUp 23328 5659 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_139 : Solves middleUp 23328 13435 :=
  leaf [.E,.I,.U,.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n243_220 : Solves middleUp 23328 21211 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.E,.E,.E,.I,.E,.I,.I,.I,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n81_58 : Solves middleUp 7776 5659 :=
  split n243_58 n243_139 n243_220

private theorem n27_4 : Solves middleUp 2592 475 :=
  split n81_4 n81_31 n81_58

private theorem n81_13 : Solves middleUp 7776 1339 :=
  leaf [.E,.I,.U,.A,.H,.H] (by decide +kernel)

private theorem n81_40 : Solves middleUp 7776 3931 :=
  leaf [.E,.I,.U,.A,.H,.H] (by decide +kernel)

private theorem n81_67 : Solves middleUp 7776 6523 :=
  leaf [.E,.E,.E,.I,.E,.E,.E,.E,.E,.E,.E,.E,.A,.O,.H,.O,.H,.O,.H,.O,.H,.H,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.E,.I,.E,.I,.A,.H,.O,.H,.O,.H,.H,.H,.H,.O,.H,.H,.H,.O,.O,.E,.A,.I,.E,.E,.E,.E,.I,.I,.I,.E,.I,.A,.H,.O,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_13 : Solves middleUp 2592 1339 :=
  split n81_13 n81_40 n81_67

private theorem n81_22 : Solves middleUp 7776 2203 :=
  leaf [.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.A,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_49 : Solves middleUp 7776 4795 :=
  leaf [.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.E,.E,.E,.E,.I,.A,.H,.O,.E,.E,.I,.I,.I,.A,.H,.H,.H,.O,.O,.E,.A,.O,.O,.O,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_76 : Solves middleUp 7776 7387 :=
  leaf [.E,.E,.E,.E,.E,.I,.E,.A,.O,.O,.H,.O,.H,.O,.H,.H,.O,.H,.H,.O,.E,.A,.I,.E,.E,.E,.E,.I,.E,.A,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.O,.H,.H,.H,.H,.H,.O,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_22 : Solves middleUp 2592 2203 :=
  split n81_22 n81_49 n81_76

private theorem n9_4 : Solves middleUp 864 475 :=
  split n27_4 n27_13 n27_22

private theorem n27_7 : Solves middleUp 2592 763 :=
  leaf [.A,.H] (by decide +kernel)

private theorem n27_16 : Solves middleUp 2592 1627 :=
  leaf [.A,.H] (by decide +kernel)

private theorem n81_25 : Solves middleUp 7776 2491 :=
  leaf [.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_52 : Solves middleUp 7776 5083 :=
  leaf [.O,.E,.E,.E,.A,.O,.H,.O,.E,.E,.I,.I,.I,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n81_79 : Solves middleUp 7776 7675 :=
  leaf [.O,.O,.H,.O,.O,.E,.E,.E,.E,.E,.E,.I,.E,.E,.I,.E,.I,.I,.A,.H,.H,.O,.E,.A,.O,.O,.H,.O,.E,.E,.I,.I,.I,.I,.I,.A,.H,.H,.H,.H,.H,.A,.H,.H,.I] (by decide +kernel)

private theorem n27_25 : Solves middleUp 2592 2491 :=
  split n81_25 n81_52 n81_79

private theorem n9_7 : Solves middleUp 864 763 :=
  split n27_7 n27_16 n27_25

private theorem n3_1 : Solves middleUp 288 187 :=
  split n9_1 n9_4 n9_7

private theorem n3_2 : Solves middleUp 288 283 :=
  leaf [.E,.I,.I] (by decide +kernel)

theorem solved : Solves middleUp 96 91 :=
  split n3_0 n3_1 n3_2

#print axioms solved
end MiddleUp91

end CollatzConjecture.PowerAdjacentWalk
