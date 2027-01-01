import Collatz.Ledger.PowerShiftWalk

/-!
# Odd shifts and one endpoint for the trit cut

Generated from the seven full ternary covers by h1_trit_shift.py.
Each leaf ends at the peeled seed or the paid interval.
-/
namespace CollatzConjecture.PowerShiftData
open PowerShiftWalk (Ready leaf split)
set_option maxHeartbeats 19000000
set_option maxRecDepth 65000

namespace Row9_79

private theorem node6_0 : Ready 512 78732 79 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .H, .I, .E, .I, .I, .D,
      .O, .H]
    (by decide +kernel)

private theorem node6_243 : Ready 512 78732 26323 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .H, .O, .E, .E, .I, .D,
      .O, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node7_486 : Ready 512 236196 52567 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .I, .E, .I,
      .E, .I, .D, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .H, .O,
      .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_1215 : Ready 512 236196 131299 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .H, .O, .E, .E, .I, .D,
      .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .O, .H,
      .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node7_1944 : Ready 512 236196 210031 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .I, .E, .E, .I, .I, .D, .O, .H,
      .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_486 : Ready 512 78732 52567 :=
  split node7_486 node7_1215 node7_1944

private theorem node5_0 : Ready 512 26244 79 :=
  split node6_0 node6_243 node6_486

private theorem node6_81 : Ready 512 78732 8827 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .H, .O, .E, .E, .I, .D,
      .O, .O, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D,
      .D, .O, .H, .H, .O, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I, .I, .I, .E, .E, .E, .E, .I,
      .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node6_324 : Ready 512 78732 35071 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .H, .O, .E, .E, .I, .D,
      .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node6_567 : Ready 512 78732 61315 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .I, .E, .I,
      .E, .I, .D, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .H,
      .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_81 : Ready 512 26244 8827 :=
  split node6_81 node6_324 node6_567

private theorem node5_162 : Ready 512 26244 17575 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .I, .E, .I,
      .E, .I, .D, .D, .O, .H, .O, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node4_0 : Ready 512 8748 79 :=
  split node5_0 node5_81 node5_162

private theorem node6_27 : Ready 512 78732 2995 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .O,
      .O, .H, .O, .O, .E, .E, .I, .D, .D, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .D, .O,
      .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I,
      .I, .I, .I, .I, .I, .E, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .H, .H, .H, .H,
      .H, .H, .H]
    (by decide +kernel)

private theorem node6_270 : Ready 512 78732 29239 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .I, .D,
      .O, .H, .H, .O, .O, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .E, .E, .I, .E,
      .I, .D, .D, .D, .O, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .O, .H, .O, .H, .H, .H, .O,
      .H, .H, .H, .H]
    (by decide +kernel)

private theorem node6_513 : Ready 512 78732 55483 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .I, .D,
      .D, .D, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node5_27 : Ready 512 26244 2995 :=
  split node6_27 node6_270 node6_513

private theorem node5_108 : Ready 512 26244 11743 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .I, .D,
      .O, .H, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .E, .E,
      .I, .D, .D, .O, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .I, .E, .E, .I, .I, .D, .O,
      .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node6_189 : Ready 512 78732 20491 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D,
      .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .I, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem node6_432 : Ready 512 78732 46735 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .E, .E, .E, .E, .I, .E, .I, .E, .I, .D, .D, .D, .O, .O, .H, .H, .O, .E, .E,
      .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_675 : Ready 512 236196 72979 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .I, .D,
      .O, .H, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .I, .I, .E, .I, .E, .E, .E, .E, .E,
      .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .H, .O, .E, .E]
    (by decide +kernel)

private theorem node7_1404 : Ready 512 236196 151711 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .I, .E, .I, .E, .E, .I,
      .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node7_2133 : Ready 512 236196 230443 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .I, .D,
      .O, .H, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .D, .O, .E, .E, .I, .E, .I, .E, .I, .D, .D, .O,
      .H, .O, .O, .H, .O, .O, .H, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_675 : Ready 512 78732 72979 :=
  split node7_675 node7_1404 node7_2133

private theorem node5_189 : Ready 512 26244 20491 :=
  split node6_189 node6_432 node6_675

private theorem node4_27 : Ready 512 8748 2995 :=
  split node5_27 node5_108 node5_189

private theorem node5_54 : Ready 512 26244 5911 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E,
      .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node5_135 : Ready 512 26244 14659 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .E, .E, .E, .E, .I, .E,
      .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_216 : Ready 512 26244 23407 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H,
      .O, .H, .H, .H, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .D, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node4_54 : Ready 512 8748 5911 :=
  split node5_54 node5_135 node5_216

private theorem node3_0 : Ready 512 2916 79 :=
  split node4_0 node4_27 node4_54

private theorem node4_9 : Ready 512 8748 1051 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .E, .I, .E, .I,
      .I, .I, .D, .O, .H, .H, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_36 : Ready 512 78732 3967 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H,
      .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H,
      .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_279 : Ready 512 78732 30211 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H,
      .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I,
      .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .O, .O, .E,
      .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .O, .H,
      .H, .H, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node6_522 : Ready 512 78732 56455 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H,
      .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O,
      .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node5_36 : Ready 512 26244 3967 :=
  split node6_36 node6_279 node6_522

private theorem node6_117 : Ready 512 78732 12715 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .I, .D, .D, .D, .O, .O, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node7_360 : Ready 512 236196 38959 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .O, .H, .O, .O, .E, .E,
      .I, .D, .D, .O, .H, .H, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I, .E, .E, .E, .E, .I, .I, .I,
      .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem node7_1089 : Ready 512 236196 117691 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .I, .D, .O, .E, .E, .E,
      .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .O, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_1818 : Ready 512 236196 196423 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .I, .E, .E, .E, .I, .E, .I, .I, .D, .D, .D, .O, .H,
      .O, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_360 : Ready 512 78732 38959 :=
  split node7_360 node7_1089 node7_1818

private theorem node6_603 : Ready 512 78732 65203 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .O,
      .H, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .D, .D, .D,
      .D, .O, .H, .O, .O, .O, .H, .O, .H, .O, .H, .O, .H, .H, .I, .D, .O, .H]
    (by decide +kernel)

private theorem node5_117 : Ready 512 26244 12715 :=
  split node6_117 node6_360 node6_603

private theorem node5_198 : Ready 512 26244 21463 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .I, .D, .D, .O, .O, .O,
      .H, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node4_36 : Ready 512 8748 3967 :=
  split node5_36 node5_117 node5_198

private theorem node5_63 : Ready 512 26244 6883 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I, .D, .D, .O, .H, .O, .H, .H, .O, .H, .H, .O, .O, .O,
      .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .I, .E, .I,
      .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node5_144 : Ready 512 26244 15631 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H,
      .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .I,
      .I, .D, .O, .H, .O, .H, .H, .H, .H, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .I, .I, .E, .E, .E,
      .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node6_225 : Ready 512 78732 24379 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .E, .I, .I, .I, .D, .O,
      .H, .H, .O, .O, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_468 : Ready 512 78732 50623 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .I, .E, .I, .E, .E, .E,
      .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H,
      .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node8_711 : Ready 512 708588 76867 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H,
      .H, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .D, .D, .O, .H, .H]
    (by decide +kernel)

private theorem node8_2898 : Ready 512 708588 313063 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .E, .I, .E, .E, .I, .I,
      .I, .D, .O, .H, .H, .O, .O, .O, .O, .O, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node8_5085 : Ready 512 708588 549259 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H,
      .H, .H, .O, .O, .H, .O, .O, .H, .H, .H, .H, .O, .H, .H, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .E,
      .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .I, .E, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H,
      .O, .H, .H, .H, .H, .I, .I, .D, .D]
    (by decide +kernel)

private theorem node7_711 : Ready 512 236196 76867 :=
  split node8_711 node8_2898 node8_5085

private theorem node7_1440 : Ready 512 236196 155599 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .I, .E, .I, .E, .E, .E,
      .E, .I, .D, .O, .O, .O, .H, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H,
      .O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .E, .E, .I,
      .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .E,
      .E, .I, .I, .I, .I, .I, .E, .I, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .I, .E, .I, .E, .I, .E, .E,
      .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .O, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_2169 : Ready 512 236196 234331 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O,
      .O, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_711 : Ready 512 78732 76867 :=
  split node7_711 node7_1440 node7_2169

private theorem node5_225 : Ready 512 26244 24379 :=
  split node6_225 node6_468 node6_711

private theorem node4_63 : Ready 512 8748 6883 :=
  split node5_63 node5_144 node5_225

private theorem node3_9 : Ready 512 2916 1051 :=
  split node4_9 node4_36 node4_63

private theorem node6_18 : Ready 512 78732 2023 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .I,
      .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_261 : Ready 512 78732 28267 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H,
      .H, .O, .H, .H, .O, .H, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I, .E, .E, .E, .E, .E,
      .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H,
      .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node7_504 : Ready 512 236196 54511 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O,
      .H, .H, .O, .H, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .E, .I, .E, .I, .E,
      .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .D, .D, .D, .D,
      .O, .H]
    (by decide +kernel)

private theorem node7_1233 : Ready 512 236196 133243 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .E, .E, .I, .I,
      .D, .O, .H, .O, .H, .H, .H, .H, .O, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node7_1962 : Ready 512 236196 211975 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .I, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H,
      .H, .H, .O, .O, .H, .O, .O, .O, .O, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E,
      .E, .E, .I, .I, .I, .I, .I, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .O, .H, .O, .H, .H, .H,
      .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node6_504 : Ready 512 78732 54511 :=
  split node7_504 node7_1233 node7_1962

private theorem node5_18 : Ready 512 26244 2023 :=
  split node6_18 node6_261 node6_504

private theorem node5_99 : Ready 512 26244 10771 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .O,
      .E, .E, .I, .D, .D, .O, .H, .H, .H, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I, .E, .E,
      .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node5_180 : Ready 512 26244 19519 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .O,
      .E, .E, .I, .D, .D, .O, .H, .H, .H, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E,
      .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H, .H,
      .H]
    (by decide +kernel)

private theorem node4_18 : Ready 512 8748 2023 :=
  split node5_18 node5_99 node5_180

private theorem node6_45 : Ready 512 78732 4939 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .O, .O, .E,
      .E, .I, .D, .D, .O, .H, .H, .H, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I, .E, .E, .I,
      .E, .I, .D, .D, .O, .H, .O, .O, .O, .H, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_288 : Ready 512 78732 31183 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .I, .I, .E, .I, .D, .D, .O, .H, .O, .H, .H, .O, .H, .H,
      .O, .H, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I, .E, .E, .I, .E, .I, .D, .O, .O, .H,
      .O, .O, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .H, .H, .H,
      .H]
    (by decide +kernel)

private theorem node6_531 : Ready 512 78732 57427 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .D, .D, .D, .O, .H, .H, .H, .O, .H,
      .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node5_45 : Ready 512 26244 4939 :=
  split node6_45 node6_288 node6_531

private theorem node5_126 : Ready 512 26244 13687 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .O, .O, .E,
      .E, .I, .D, .D, .O, .H, .H, .H, .H, .I, .E, .I, .D, .O, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_207 : Ready 512 78732 22435 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .D, .D, .O, .O, .H, .H, .O, .H, .H, .O, .O, .O, .O, .H,
      .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H,
      .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node6_450 : Ready 512 78732 48679 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .D, .D, .D, .O, .H, .O, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_693 : Ready 512 78732 74923 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .D, .D, .O, .O, .H, .H, .O, .H, .H, .O, .E, .E, .E, .E,
      .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .O, .O, .O, .O, .H, .H, .O, .E, .E, .I,
      .D, .D, .O, .H, .H, .I, .I, .E, .I, .I, .E, .I, .I, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O,
      .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_207 : Ready 512 26244 22435 :=
  split node6_207 node6_450 node6_693

private theorem node4_45 : Ready 512 8748 4939 :=
  split node5_45 node5_126 node5_207

private theorem node5_72 : Ready 512 26244 7855 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .O,
      .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .I, .E, .E, .E, .I, .E, .I, .E,
      .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .H, .H,
      .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_153 : Ready 512 78732 16603 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .E, .I, .E, .I, .I, .D, .D, .O, .O, .H, .H, .O, .O,
      .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .E,
      .E, .I, .E, .E, .I, .I, .E, .I, .I, .I, .D, .D, .O, .O, .O, .O, .H, .O, .H, .H, .H, .H, .O, .E, .E,
      .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H,
      .H, .H, .H]
    (by decide +kernel)

private theorem node6_396 : Ready 512 78732 42847 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .E, .I, .E, .I, .I, .D, .D, .D, .O, .H, .O, .H, .H,
      .H, .H, .I, .I, .I]
    (by decide +kernel)

private theorem node6_639 : Ready 512 78732 69091 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .E, .I, .E, .I, .I, .D, .D, .O, .O, .H, .H, .O, .O,
      .O, .H, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .E, .I, .I, .I, .I, .D,
      .O, .H, .H, .H, .O, .O, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node5_153 : Ready 512 26244 16603 :=
  split node6_153 node6_396 node6_639

private theorem node6_234 : Ready 512 78732 25351 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .O,
      .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .I, .E, .E, .E, .I, .E, .I, .E,
      .I, .E, .I, .I, .I, .D, .D, .D, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_477 : Ready 512 78732 51595 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H,
      .H, .H, .H, .O, .O, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .E, .I, .E, .E, .E, .I,
      .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I,
      .E, .I, .E, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O, .O, .O, .H, .H, .H, .H, .H, .O, .H, .H, .H,
      .H]
    (by decide +kernel)

private theorem node8_720 : Ready 512 708588 77839 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .E, .E,
      .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .I, .I, .E, .I, .E, .E, .I, .I, .E,
      .E, .I, .D, .D, .O, .H, .H, .H, .H, .O, .H, .H, .H, .H, .H, .O, .O, .O, .O, .H, .O, .H, .O, .H, .H,
      .H]
    (by decide +kernel)

private theorem node8_2907 : Ready 512 708588 314035 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .E, .E, .I, .E, .I, .I, .E, .I, .D, .D, .O, .H, .O, .H, .H, .H,
      .O, .O, .O, .O, .H, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node8_5094 : Ready 512 708588 550231 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H,
      .H, .H, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O,
      .O, .H, .H, .H, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node7_720 : Ready 512 236196 77839 :=
  split node8_720 node8_2907 node8_5094

private theorem node7_1449 : Ready 512 236196 156571 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .E, .I, .D, .D, .D, .O,
      .O, .H, .O, .H, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node7_2178 : Ready 512 236196 235303 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .H, .I, .E,
      .I, .I, .D, .O, .H, .O, .O, .O, .O, .H, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_720 : Ready 512 78732 77839 :=
  split node7_720 node7_1449 node7_2178

private theorem node5_234 : Ready 512 26244 25351 :=
  split node6_234 node6_477 node6_720

private theorem node4_72 : Ready 512 8748 7855 :=
  split node5_72 node5_153 node5_234

private theorem node3_18 : Ready 512 2916 2023 :=
  split node4_18 node4_45 node4_72

private theorem node2_0 : Ready 512 972 79 :=
  split node3_0 node3_9 node3_18

private theorem node2_3 : Ready 512 972 403 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O,
      .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_6 : Ready 512 26244 727 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .I, .E, .I,
      .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_87 : Ready 512 78732 9475 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .E, .E,
      .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .O, .H, .H, .O, .H, .O, .O, .H, .O, .O, .E, .E, .I,
      .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .H, .O, .O, .H, .O,
      .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .D, .D, .D, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node7_330 : Ready 512 236196 35719 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .E, .I, .I,
      .I, .D, .D, .O, .O, .O, .O, .H, .O, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node8_1059 : Ready 512 708588 114451 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .O, .E, .E, .I, .D,
      .O, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node8_3246 : Ready 512 708588 350647 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .E, .I, .I,
      .I, .D, .O, .H, .H, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .H, .O, .H, .O, .H, .H,
      .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node8_5433 : Ready 512 708588 586843 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .I, .I, .D, .D, .D, .O, .H, .O, .O, .O, .H, .O, .H,
      .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem node7_1059 : Ready 512 236196 114451 :=
  split node8_1059 node8_3246 node8_5433

private theorem node7_1788 : Ready 512 236196 193183 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .O, .O, .O, .O,
      .O, .O, .H, .H, .I, .E, .I, .I, .I, .I, .I, .I, .I, .E, .I, .D]
    (by decide +kernel)

private theorem node6_330 : Ready 512 78732 35719 :=
  split node7_330 node7_1059 node7_1788

private theorem node6_573 : Ready 512 78732 61963 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H,
      .O, .O, .H, .H, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .I, .I, .D,
      .O, .H, .H, .O, .O, .H, .H, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .I, .I, .E, .E,
      .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I,
      .E, .I, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .H, .H, .H, .H, .H, .O, .H, .H, .H, .H,
      .O, .O]
    (by decide +kernel)

private theorem node5_87 : Ready 512 26244 9475 :=
  split node6_87 node6_330 node6_573

private theorem node6_168 : Ready 512 78732 18223 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .O,
      .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .I, .E, .E, .I, .D, .D, .O, .H]
    (by decide +kernel)

private theorem node7_411 : Ready 512 236196 44467 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O,
      .H, .H, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .D, .D, .O, .H, .O, .O, .H, .H,
      .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node8_1140 : Ready 512 708588 123199 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I, .I, .D, .D, .O, .O, .H, .H, .H, .H, .O, .E, .E, .E,
      .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node10_3327 : Ready 512 6377292 359395 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .I, .E, .I, .I, .I, .D, .D, .D, .D, .D,
      .O, .H, .H, .O, .O, .O, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node10_23010 : Ready 512 6377292 2485159 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H,
      .O, .H, .H, .H, .H, .O, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node11_42693 : Ready 512 19131876 4610923 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .E, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .I, .D, .D,
      .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .I, .I, .I, .I]
    (by decide +kernel)

private theorem node11_101742 : Ready 512 19131876 10988215 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .I,
      .D, .D, .D, .O, .O, .H, .H, .O, .O, .O, .H, .O, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O,
      .O]
    (by decide +kernel)

private theorem node11_160791 : Ready 512 19131876 17365507 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I, .I, .D, .D, .O, .O, .H, .H, .H, .H, .O, .O, .O, .O,
      .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .I, .I, .I, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .I, .I,
      .D, .O, .H, .H, .I, .I]
    (by decide +kernel)

private theorem node10_42693 : Ready 512 6377292 4610923 :=
  split node11_42693 node11_101742 node11_160791

private theorem node9_3327 : Ready 512 2125764 359395 :=
  split node10_3327 node10_23010 node10_42693

private theorem node9_9888 : Ready 512 2125764 1067983 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I, .I, .D, .D, .O, .O, .H, .H, .I, .E, .E, .E, .I, .I,
      .I, .D, .O, .H, .H, .O, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node9_16449 : Ready 512 2125764 1776571 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I, .I, .D, .D, .O, .O, .H, .H, .H, .H, .O, .O, .O, .O,
      .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .I, .I, .I, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .D, .O,
      .H, .H, .I, .I]
    (by decide +kernel)

private theorem node8_3327 : Ready 512 708588 359395 :=
  split node9_3327 node9_9888 node9_16449

private theorem node8_5514 : Ready 512 708588 595591 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .I, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .D, .O,
      .H, .H, .O, .H, .O, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node7_1140 : Ready 512 236196 123199 :=
  split node8_1140 node8_3327 node8_5514

private theorem node7_1869 : Ready 512 236196 201931 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I, .I, .D, .D, .O, .O, .H, .H, .H, .H, .O, .O, .E, .E,
      .E, .E, .E, .E, .E, .E, .I, .D, .D, .D, .D, .O, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_411 : Ready 512 78732 44467 :=
  split node7_411 node7_1140 node7_1869

private theorem node6_654 : Ready 512 78732 70711 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .E, .E, .E, .I,
      .I, .I, .I, .I, .D, .D, .O, .O, .O, .H, .O, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_168 : Ready 512 26244 18223 :=
  split node6_168 node6_411 node6_654

private theorem node4_6 : Ready 512 8748 727 :=
  split node5_6 node5_87 node5_168

private theorem node6_33 : Ready 512 78732 3643 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .E, .I, .I, .D, .D,
      .O, .O, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_276 : Ready 512 236196 29887 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H,
      .H, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H,
      .H, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node7_1005 : Ready 512 236196 108619 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .E, .I, .I, .D, .O,
      .H, .O, .H, .H, .H, .H, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem node8_1734 : Ready 512 708588 187351 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .I, .I, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O,
      .O, .H, .O, .H, .H, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node8_3921 : Ready 512 708588 423547 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .D, .D, .O, .H,
      .O, .O, .H, .H, .H, .H, .O, .H, .H, .I, .E, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .O, .H,
      .H]
    (by decide +kernel)

private theorem node8_6108 : Ready 512 708588 659743 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .E, .E, .E, .I, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H,
      .H, .O, .H, .O, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .O, .E, .E, .E, .E, .I,
      .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H,
      .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node7_1734 : Ready 512 236196 187351 :=
  split node8_1734 node8_3921 node8_6108

private theorem node6_276 : Ready 512 78732 29887 :=
  split node7_276 node7_1005 node7_1734

private theorem node6_519 : Ready 512 78732 56131 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .O,
      .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I,
      .I, .I, .I, .I, .D]
    (by decide +kernel)

private theorem node5_33 : Ready 512 26244 3643 :=
  split node6_33 node6_276 node6_519

private theorem node7_114 : Ready 512 236196 12391 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .E, .I, .E, .I,
      .I, .I, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .O, .H, .O, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H,
      .O]
    (by decide +kernel)

private theorem node8_843 : Ready 512 708588 91123 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .I, .E, .E, .E, .I, .I,
      .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node8_3030 : Ready 512 708588 327319 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .H, .O, .E,
      .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node8_5217 : Ready 512 708588 563515 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .E, .E,
      .I, .I, .I, .D, .D, .D, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node7_843 : Ready 512 236196 91123 :=
  split node8_843 node8_3030 node8_5217

private theorem node7_1572 : Ready 512 236196 169855 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .E, .E,
      .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .H, .H, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .D,
      .O, .O, .H, .H, .O, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_114 : Ready 512 78732 12391 :=
  split node7_114 node7_843 node7_1572

private theorem node7_357 : Ready 512 236196 38635 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .E, .E, .E, .E, .I, .E, .I, .I,
      .I, .I, .D, .O, .H, .H, .H, .O, .O, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_1086 : Ready 512 236196 117367 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I,
      .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H]
    (by decide +kernel)

private theorem node7_1815 : Ready 512 236196 196099 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .D, .D, .D, .O, .H, .H, .O, .O, .O,
      .H, .O, .O, .E, .E, .I, .D, .D, .D, .D, .O, .H, .H]
    (by decide +kernel)

private theorem node6_357 : Ready 512 78732 38635 :=
  split node7_357 node7_1086 node7_1815

private theorem node7_600 : Ready 512 236196 64879 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H,
      .O, .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .D, .O,
      .O, .O, .O, .O, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I, .I, .I, .I, .I, .E, .E, .I, .I,
      .D, .O, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node7_1329 : Ready 512 236196 143611 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .I, .E, .I, .E, .I, .I,
      .D, .O, .H, .O, .O, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node8_2058 : Ready 512 708588 222343 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I,
      .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .I, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem node8_4245 : Ready 512 708588 458539 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .E, .E, .I, .I,
      .I, .I, .I, .D, .D, .O, .O, .O, .H, .O, .O, .H, .O, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node8_6432 : Ready 512 708588 694735 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O,
      .O, .H, .O, .O, .H, .H, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node7_2058 : Ready 512 236196 222343 :=
  split node8_2058 node8_4245 node8_6432

private theorem node6_600 : Ready 512 78732 64879 :=
  split node7_600 node7_1329 node7_2058

private theorem node5_114 : Ready 512 26244 12391 :=
  split node6_114 node6_357 node6_600

private theorem node7_195 : Ready 512 236196 21139 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H,
      .H, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .O, .O, .E, .E, .E,
      .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node7_924 : Ready 512 236196 99871 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .I, .E, .I, .E, .I, .I, .D, .D, .O, .O,
      .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .O, .H, .H, .O, .H,
      .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_1653 : Ready 512 236196 178603 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .E, .E,
      .I, .I, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .O, .O, .H, .O, .O, .H, .H, .O, .O, .H, .H, .O,
      .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .E, .E, .I, .I, .E, .I,
      .E, .I, .I, .D, .O, .E, .E, .I, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O, .H,
      .O, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_195 : Ready 512 78732 21139 :=
  split node7_195 node7_924 node7_1653

private theorem node6_438 : Ready 512 78732 47383 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H,
      .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H, .H, .O, .O, .O, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I,
      .I, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .I,
      .D, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node6_681 : Ready 512 78732 73627 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O,
      .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H, .H, .O, .O, .O, .O, .O, .O, .O, .H, .H, .I, .E, .I,
      .I, .I, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I,
      .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node5_195 : Ready 512 26244 21139 :=
  split node6_195 node6_438 node6_681

private theorem node4_33 : Ready 512 8748 3643 :=
  split node5_33 node5_114 node5_195

private theorem node7_60 : Ready 512 236196 6559 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O,
      .O, .H, .H, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .E, .I, .I, .E, .E, .I,
      .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node7_789 : Ready 512 236196 85291 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O,
      .O, .H, .O, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O,
      .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .H, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H,
      .H, .H, .O, .H, .H, .H, .H, .O, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .I, .I, .I, .I, .I, .I]
    (by decide +kernel)

private theorem node7_1518 : Ready 512 236196 164023 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O,
      .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node6_60 : Ready 512 78732 6559 :=
  split node7_60 node7_789 node7_1518

private theorem node7_303 : Ready 512 236196 32803 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node7_1032 : Ready 512 236196 111535 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H,
      .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H,
      .H, .O, .H, .H, .H, .H, .I, .I, .I, .I, .I]
    (by decide +kernel)

private theorem node7_1761 : Ready 512 236196 190267 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O,
      .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .O, .O, .O, .O, .O, .O, .H, .H, .I, .E,
      .I, .I, .I, .I, .I, .I, .I, .I, .I]
    (by decide +kernel)

private theorem node6_303 : Ready 512 78732 32803 :=
  split node7_303 node7_1032 node7_1761

private theorem node6_546 : Ready 512 78732 59047 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .I, .E, .E,
      .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_60 : Ready 512 26244 6559 :=
  split node6_60 node6_303 node6_546

private theorem node5_141 : Ready 512 26244 15307 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .O, .O, .O, .O, .H, .H,
      .I, .E, .I, .I, .I, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .E,
      .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I,
      .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node8_222 : Ready 512 708588 24055 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .E, .I, .D, .O,
      .O, .H, .O, .O, .H, .O, .H, .O, .O, .O, .H, .H, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I,
      .I, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .H, .H, .H, .O, .E, .E, .E, .E, .E,
      .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node9_2409 : Ready 512 2125764 260251 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .I, .I, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O,
      .O, .O, .H, .O, .O, .H, .H, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node9_8970 : Ready 512 2125764 968839 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .E, .E, .I, .E,
      .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H,
      .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node9_15531 : Ready 512 2125764 1677427 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .E, .I, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .H, .O,
      .H, .H, .H, .H, .I, .E, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .O, .H, .O, .H, .O, .H, .O, .H]
    (by decide +kernel)

private theorem node8_2409 : Ready 512 708588 260251 :=
  split node9_2409 node9_8970 node9_15531

private theorem node8_4596 : Ready 512 708588 496447 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O,
      .H, .O, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node7_222 : Ready 512 236196 24055 :=
  split node8_222 node8_2409 node8_4596

private theorem node7_951 : Ready 512 236196 102787 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O,
      .O, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .D,
      .D, .D, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node7_1680 : Ready 512 236196 181519 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .I, .E, .E, .E, .I, .I,
      .D, .D, .O, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_222 : Ready 512 78732 24055 :=
  split node7_222 node7_951 node7_1680

private theorem node6_465 : Ready 512 78732 50299 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O,
      .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O,
      .H, .O, .H, .H, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_708 : Ready 512 236196 76543 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O,
      .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node8_1437 : Ready 512 708588 155275 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .I, .E, .I, .D, .D, .O, .H, .O, .E, .E, .I, .E, .E,
      .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .H, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E,
      .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .H,
      .H]
    (by decide +kernel)

private theorem node8_3624 : Ready 512 708588 391471 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .H, .O, .O, .H,
      .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H,
      .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node8_5811 : Ready 512 708588 627667 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O,
      .O, .H, .O, .H, .O, .O, .H, .H, .H, .O, .H, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I,
      .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node7_1437 : Ready 512 236196 155275 :=
  split node8_1437 node8_3624 node8_5811

private theorem node7_2166 : Ready 512 236196 234007 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H,
      .O, .H, .H, .H, .H, .I, .I, .D]
    (by decide +kernel)

private theorem node6_708 : Ready 512 78732 76543 :=
  split node7_708 node7_1437 node7_2166

private theorem node5_222 : Ready 512 26244 24055 :=
  split node6_222 node6_465 node6_708

private theorem node4_60 : Ready 512 8748 6559 :=
  split node5_60 node5_141 node5_222

private theorem node3_6 : Ready 512 2916 727 :=
  split node4_6 node4_33 node4_60

private theorem node7_15 : Ready 512 236196 1699 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .E, .E, .I,
      .I, .D, .O, .H, .O, .E, .E, .I, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .O, .O, .H, .H,
      .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_744 : Ready 512 236196 80431 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H,
      .H, .O, .H, .H, .O, .O, .H, .H, .O, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I,
      .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .O, .O, .H, .O, .O, .O, .H, .H, .H, .O, .O, .O, .H, .H, .I,
      .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D,
      .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .E, .E, .I, .I, .I, .I, .D, .D, .D,
      .O, .H, .H, .O, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node7_1473 : Ready 512 236196 159163 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O, .H, .H, .O, .E,
      .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H,
      .H]
    (by decide +kernel)

private theorem node6_15 : Ready 512 78732 1699 :=
  split node7_15 node7_744 node7_1473

private theorem node8_258 : Ready 512 708588 27943 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H,
      .H, .H, .O, .O, .H, .H, .O, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .D, .D, .O,
      .H, .O, .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node8_2445 : Ready 512 708588 264139 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .E, .E,
      .I, .E, .E, .I, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .H, .O, .O, .H, .H, .H, .H, .H, .O, .E, .E,
      .I, .E, .E, .I, .I, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H, .O, .O, .H, .H, .O, .H,
      .H, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node8_4632 : Ready 512 708588 500335 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .D, .D, .O, .H,
      .O, .O, .H, .O, .H, .H, .H, .H, .H, .O, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I,
      .E, .E, .I, .D, .D, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node7_258 : Ready 512 236196 27943 :=
  split node8_258 node8_2445 node8_4632

private theorem node7_987 : Ready 512 236196 106675 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .E, .E, .I,
      .D, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H,
      .O, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node7_1716 : Ready 512 236196 185407 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O, .O,
      .H, .O, .H, .H, .H, .O, .E, .E, .I, .I, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .E, .I, .I, .I, .I,
      .D, .O, .H, .H, .H, .O, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I,
      .I, .I, .I, .I, .I, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .O, .H, .O, .H, .O, .H,
      .H]
    (by decide +kernel)

private theorem node6_258 : Ready 512 78732 27943 :=
  split node7_258 node7_987 node7_1716

private theorem node7_501 : Ready 512 236196 54187 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .I, .E, .I,
      .E, .I, .I, .I, .D, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H, .O, .H,
      .H, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_1230 : Ready 512 236196 132919 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H,
      .H, .H, .I, .E, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .O, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem node7_1959 : Ready 512 236196 211651 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .I, .I, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .H, .H,
      .O, .O, .O, .H, .H, .O, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H,
      .H, .H, .H]
    (by decide +kernel)

private theorem node6_501 : Ready 512 78732 54187 :=
  split node7_501 node7_1230 node7_1959

private theorem node5_15 : Ready 512 26244 1699 :=
  split node6_15 node6_258 node6_501

private theorem node7_96 : Ready 512 236196 10447 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .E, .E,
      .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .O, .O, .E,
      .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .E, .E, .I, .I, .I, .I, .I, .D, .D, .O, .O, .O, .H, .O, .O,
      .H, .O, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node7_825 : Ready 512 236196 89179 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .D, .D, .D, .D, .D, .D, .O, .H, .H, .I]
    (by decide +kernel)

private theorem node7_1554 : Ready 512 236196 167911 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .D, .D, .D, .D, .O, .H, .H, .H, .O, .O, .E, .E, .I, .D,
      .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H,
      .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node6_96 : Ready 512 78732 10447 :=
  split node7_96 node7_825 node7_1554

private theorem node6_339 : Ready 512 78732 36691 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .E, .E,
      .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .O, .E, .E,
      .E, .E, .E, .E, .I, .I, .I, .I, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .O, .H, .O, .H,
      .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node6_582 : Ready 512 78732 62935 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .D, .D, .D, .D, .O, .H, .H, .H, .O, .O, .E, .E, .I, .D,
      .O, .O, .O, .O, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I, .I, .I, .I, .E, .E, .I, .I, .D,
      .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node5_96 : Ready 512 26244 10447 :=
  split node6_96 node6_339 node6_582

private theorem node6_177 : Ready 512 78732 19195 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .E, .I, .E, .I,
      .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E,
      .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_420 : Ready 512 78732 45439 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O,
      .O, .H, .O, .H, .H, .H, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I, .E, .E, .I, .D, .D,
      .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_663 : Ready 512 78732 71683 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .D, .D, .D, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I,
      .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node5_177 : Ready 512 26244 19195 :=
  split node6_177 node6_420 node6_663

private theorem node4_15 : Ready 512 8748 1699 :=
  split node5_15 node5_96 node5_177

private theorem node5_42 : Ready 512 26244 4615 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H,
      .H, .H, .I, .I, .D]
    (by decide +kernel)

private theorem node6_123 : Ready 512 78732 13363 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .H, .O, .H,
      .H, .H, .O, .O, .O, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I,
      .D, .D, .D, .D, .O, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_366 : Ready 512 78732 39607 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .I, .E, .I, .D, .D, .O, .H, .O, .E, .E, .I, .E, .E,
      .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .H, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E,
      .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .H,
      .H]
    (by decide +kernel)

private theorem node7_609 : Ready 512 236196 65851 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .I, .E, .I, .D, .D, .O, .H, .O, .E, .E, .I, .I, .E,
      .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .H, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_1338 : Ready 512 236196 144583 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .E, .E, .I,
      .I, .D, .O, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .O, .H, .O, .H, .H,
      .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_2067 : Ready 512 236196 223315 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .E, .I, .E, .I, .I, .E, .I, .E, .I, .D, .D, .O, .H,
      .O, .O, .H, .H, .H, .H, .O, .H, .H, .I, .E, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .O, .H,
      .H, .H]
    (by decide +kernel)

private theorem node6_609 : Ready 512 78732 65851 :=
  split node7_609 node7_1338 node7_2067

private theorem node5_123 : Ready 512 26244 13363 :=
  split node6_123 node6_366 node6_609

private theorem node5_204 : Ready 512 26244 22111 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .E, .I, .I,
      .D, .O, .H, .O, .O, .O, .H, .H, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node4_42 : Ready 512 8748 4615 :=
  split node5_42 node5_123 node5_204

private theorem node4_69 : Ready 512 8748 7531 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .E, .E, .I,
      .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node3_15 : Ready 512 2916 1699 :=
  split node4_15 node4_42 node4_69

private theorem node5_24 : Ready 512 26244 2671 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .E, .E,
      .I, .E, .I, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D,
      .O, .H, .H, .I, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H,
      .O]
    (by decide +kernel)

private theorem node5_105 : Ready 512 26244 11419 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H,
      .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O,
      .H, .H, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O,
      .H, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node6_186 : Ready 512 78732 20167 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E,
      .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H,
      .H]
    (by decide +kernel)

private theorem node6_429 : Ready 512 78732 46411 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem node6_672 : Ready 512 78732 72655 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O,
      .H, .O, .H, .H, .H, .H, .O, .O, .O]
    (by decide +kernel)

private theorem node5_186 : Ready 512 26244 20167 :=
  split node6_186 node6_429 node6_672

private theorem node4_24 : Ready 512 8748 2671 :=
  split node5_24 node5_105 node5_186

private theorem node4_51 : Ready 512 8748 5587 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .E, .E, .E, .E, .I, .E,
      .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_78 : Ready 512 236196 8503 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H,
      .H, .I, .I]
    (by decide +kernel)

private theorem node8_807 : Ready 512 708588 87235 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .E, .E, .I, .I, .E, .I, .I, .D, .O, .H, .O,
      .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .D]
    (by decide +kernel)

private theorem node8_2994 : Ready 512 708588 323431 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .H,
      .H, .I, .I]
    (by decide +kernel)

private theorem node9_5181 : Ready 512 2125764 559627 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .E, .I, .I, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H,
      .H, .O, .O, .O, .H, .H, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem node9_11742 : Ready 512 2125764 1268215 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O,
      .H, .H, .O, .H, .O, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem node9_18303 : Ready 512 2125764 1976803 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E,
      .E, .E, .I, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .O, .O,
      .O, .O, .O, .H, .O, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node8_5181 : Ready 512 708588 559627 :=
  split node9_5181 node9_11742 node9_18303

private theorem node7_807 : Ready 512 236196 87235 :=
  split node8_807 node8_2994 node8_5181

private theorem node7_1536 : Ready 512 236196 165967 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .I, .E, .I,
      .E, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O, .O, .O, .H, .H, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_78 : Ready 512 78732 8503 :=
  split node7_78 node7_807 node7_1536

private theorem node6_321 : Ready 512 78732 34747 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .E, .E,
      .E, .E, .I, .D, .D, .D, .O, .O, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_564 : Ready 512 78732 60991 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .I, .I, .D, .O, .H, .H, .I, .I]
    (by decide +kernel)

private theorem node5_78 : Ready 512 26244 8503 :=
  split node6_78 node6_321 node6_564

private theorem node7_159 : Ready 512 236196 17251 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .H, .O,
      .H, .H]
    (by decide +kernel)

private theorem node7_888 : Ready 512 236196 95983 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I,
      .I, .I, .E, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H,
      .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem node7_1617 : Ready 512 236196 174715 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .E, .E,
      .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_159 : Ready 512 78732 17251 :=
  split node7_159 node7_888 node7_1617

private theorem node6_402 : Ready 512 78732 43495 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I,
      .D, .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H,
      .O, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node6_645 : Ready 512 78732 69739 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .I, .E, .I, .D, .O, .O, .H, .H]
    (by decide +kernel)

private theorem node5_159 : Ready 512 26244 17251 :=
  split node6_159 node6_402 node6_645

private theorem node5_240 : Ready 512 26244 25999 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .I, .E, .E,
      .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node4_78 : Ready 512 8748 8503 :=
  split node5_78 node5_159 node5_240

private theorem node3_24 : Ready 512 2916 2671 :=
  split node4_24 node4_51 node4_78

private theorem node2_6 : Ready 512 972 727 :=
  split node3_6 node3_15 node3_24

private theorem node1_0 : Ready 512 324 79 :=
  split node2_0 node2_3 node2_6

private theorem node1_1 : Ready 512 324 187 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O]
    (by decide +kernel)

private theorem node4_2 : Ready 512 8748 295 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E,
      .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node4_29 : Ready 512 8748 3211 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O,
      .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node4_56 : Ready 512 8748 6127 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E,
      .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I,
      .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H,
      .H, .H]
    (by decide +kernel)

private theorem node3_2 : Ready 512 2916 295 :=
  split node4_2 node4_29 node4_56

private theorem node6_11 : Ready 512 78732 1267 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .I, .I, .E, .E, .E, .E, .E, .I, .D, .O,
      .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node6_254 : Ready 512 78732 27511 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem node6_497 : Ready 512 78732 53755 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .E, .E, .I, .D, .O, .O, .O,
      .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .H, .H, .H, .O,
      .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node5_11 : Ready 512 26244 1267 :=
  split node6_11 node6_254 node6_497

private theorem node5_92 : Ready 512 26244 10015 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .D, .O, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O,
      .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_173 : Ready 512 26244 18763 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E,
      .I, .E, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O,
      .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node4_11 : Ready 512 8748 1267 :=
  split node5_11 node5_92 node5_173

private theorem node4_38 : Ready 512 8748 4183 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .E, .I,
      .D, .O, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_65 : Ready 512 26244 7099 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .D, .D, .D, .O, .H, .H, .I]
    (by decide +kernel)

private theorem node6_146 : Ready 512 78732 15847 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E,
      .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E,
      .E, .E, .I, .I, .D, .D, .D, .O, .H, .O, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node6_389 : Ready 512 78732 42091 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .D, .O, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O,
      .H, .O, .H, .O, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_632 : Ready 512 78732 68335 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E,
      .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O,
      .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node5_146 : Ready 512 26244 15847 :=
  split node6_146 node6_389 node6_632

private theorem node5_227 : Ready 512 26244 24595 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H,
      .O, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node4_65 : Ready 512 8748 7099 :=
  split node5_65 node5_146 node5_227

private theorem node3_11 : Ready 512 2916 1267 :=
  split node4_11 node4_38 node4_65

private theorem node4_20 : Ready 512 8748 2239 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .D, .D, .O, .H, .O, .O, .H, .O, .H, .H, .H,
      .H, .O]
    (by decide +kernel)

private theorem node6_47 : Ready 512 78732 5155 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .E, .E,
      .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_290 : Ready 512 78732 31399 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H,
      .H, .O, .H, .O, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_533 : Ready 512 236196 57643 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H,
      .H, .H, .O, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .H, .O, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E,
      .E, .E, .E, .I, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node7_1262 : Ready 512 236196 136375 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .I, .I, .E, .E, .E, .I, .I, .I, .D, .O,
      .H, .H, .O, .O, .H, .O, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_1991 : Ready 512 236196 215107 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .I, .E, .E, .E, .E, .E,
      .I, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .H, .H, .O, .H, .H, .O, .H, .O, .H, .H, .H,
      .H, .O]
    (by decide +kernel)

private theorem node6_533 : Ready 512 78732 57643 :=
  split node7_533 node7_1262 node7_1991

private theorem node5_47 : Ready 512 26244 5155 :=
  split node6_47 node6_290 node6_533

private theorem node6_128 : Ready 512 78732 13903 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O, .O, .H, .O, .E,
      .E, .I, .I, .E, .E, .I, .E, .I, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .H,
      .H, .O, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_371 : Ready 512 78732 40147 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D,
      .D, .O, .H, .H, .H, .O, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H]
    (by decide +kernel)

private theorem node6_614 : Ready 512 78732 66391 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O,
      .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .H, .O, .H,
      .H, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .O, .H, .O, .O, .E, .E,
      .I, .D, .D, .O, .H, .H]
    (by decide +kernel)

private theorem node5_128 : Ready 512 26244 13903 :=
  split node6_128 node6_371 node6_614

private theorem node5_209 : Ready 512 26244 22651 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .H, .H, .O, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node4_47 : Ready 512 8748 5155 :=
  split node5_47 node5_128 node5_209

private theorem node6_74 : Ready 512 78732 8071 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .I, .E, .E, .E, .E, .E,
      .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_317 : Ready 512 78732 34315 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I,
      .I, .I, .D, .O, .H, .H, .H, .O, .O, .O, .H, .H, .H, .H, .H, .H, .H, .O, .E, .E, .I, .I, .E, .E, .E,
      .E, .I, .D, .D, .O, .H, .H, .O, .H, .H, .H, .O, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H]
    (by decide +kernel)

private theorem node6_560 : Ready 512 78732 60559 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O,
      .O, .H, .H, .O, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H,
      .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node5_74 : Ready 512 26244 8071 :=
  split node6_74 node6_317 node6_560

private theorem node5_155 : Ready 512 26244 16819 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .I, .E, .E, .E, .I, .E,
      .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_236 : Ready 512 26244 25567 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H,
      .H, .H, .H, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H,
      .H, .H, .O, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E,
      .I, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .H, .O, .O, .O, .O, .O, .O, .H, .O,
      .E, .E, .I, .I, .I, .I, .I, .I, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .H, .H,
      .H, .H, .H]
    (by decide +kernel)

private theorem node4_74 : Ready 512 8748 8071 :=
  split node5_74 node5_155 node5_236

private theorem node3_20 : Ready 512 2916 2239 :=
  split node4_20 node4_47 node4_74

private theorem node2_2 : Ready 512 972 295 :=
  split node3_2 node3_11 node3_20

private theorem node3_5 : Ready 512 2916 619 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node4_14 : Ready 512 8748 1591 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .E, .E, .I, .E, .E, .I, .I,
      .D, .O, .H, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_41 : Ready 512 78732 4507 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E,
      .E, .I, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .H, .H, .O, .H, .H, .H, .H, .H, .O,
      .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D,
      .D, .D]
    (by decide +kernel)

private theorem node6_284 : Ready 512 78732 30751 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E,
      .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_527 : Ready 512 236196 56995 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H,
      .O, .H, .H, .H, .O, .H, .H, .H, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .I, .I,
      .D, .D, .D, .O, .H, .H, .H, .H, .O, .O, .O, .O, .O, .O, .H, .H, .H, .O, .E, .E, .I, .I, .D, .D, .D]
    (by decide +kernel)

private theorem node7_1256 : Ready 512 236196 135727 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O,
      .H, .O, .E, .E, .I, .I, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .I, .E, .E, .I,
      .D, .O, .O, .O, .O, .H, .O, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_1985 : Ready 512 236196 214459 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H,
      .H, .O, .O, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E,
      .I, .E, .I, .D, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .H, .H,
      .O, .H, .H, .H, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_527 : Ready 512 78732 56995 :=
  split node7_527 node7_1256 node7_1985

private theorem node5_41 : Ready 512 26244 4507 :=
  split node6_41 node6_284 node6_527

private theorem node5_122 : Ready 512 26244 13255 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H,
      .H, .O, .H, .O, .O, .H, .H, .O, .O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I,
      .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .O, .O, .O, .O, .O, .O, .O, .O, .H, .O, .E, .E, .I,
      .I, .I, .I, .I, .I, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .H,
      .H, .H]
    (by decide +kernel)

private theorem node5_203 : Ready 512 26244 22003 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .D, .D, .D, .O, .H, .O, .O, .H, .H, .H,
      .H, .H, .O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O,
      .H, .O, .H, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node4_41 : Ready 512 8748 4507 :=
  split node5_41 node5_122 node5_203

private theorem node4_68 : Ready 512 8748 7423 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .I, .D, .O,
      .H, .H, .H, .O, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node3_14 : Ready 512 2916 1591 :=
  split node4_14 node4_41 node4_68

private theorem node4_23 : Ready 512 8748 2563 :=
  leaf
    [.E, .E, .E, .I, .E, .I, .D, .D, .D, .O, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node5_50 : Ready 512 26244 5479 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .D, .O,
      .O, .H, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_131 : Ready 512 26244 14227 :=
  leaf
    [.E, .E, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .I,
      .E, .I, .D, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O,
      .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node5_212 : Ready 512 26244 22975 :=
  leaf
    [.E, .E, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .I,
      .E, .I, .D, .D, .O, .H, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node4_50 : Ready 512 8748 5479 :=
  split node5_50 node5_131 node5_212

private theorem node6_77 : Ready 512 78732 8395 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .O, .E, .E, .I, .E, .I, .E, .I, .I, .D,
      .O, .H, .O, .O, .H, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_320 : Ready 512 78732 34639 :=
  leaf
    [.E, .E, .E, .I, .E, .I, .D, .D, .O, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .D, .D, .O,
      .H, .O, .O, .H, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_563 : Ready 512 78732 60883 :=
  leaf
    [.E, .E, .E, .I, .E, .I, .D, .D, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O,
      .O, .O, .H, .O, .H, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I,
      .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node5_77 : Ready 512 26244 8395 :=
  split node6_77 node6_320 node6_563

private theorem node5_158 : Ready 512 26244 17143 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .I, .E, .I,
      .D, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .O, .H, .H,
      .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_239 : Ready 512 26244 25891 :=
  leaf
    [.E, .E, .E, .I, .E, .I, .D, .D, .O, .H, .O, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O,
      .H, .H, .H]
    (by decide +kernel)

private theorem node4_77 : Ready 512 8748 8395 :=
  split node5_77 node5_158 node5_239

private theorem node3_23 : Ready 512 2916 2563 :=
  split node4_23 node4_50 node4_77

private theorem node2_5 : Ready 512 972 619 :=
  split node3_5 node3_14 node3_23

private theorem node5_8 : Ready 512 26244 943 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .O,
      .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .E, .E, .I, .E, .E, .I, .I, .D, .D, .O, .O, .H,
      .O, .O, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .D, .O, .E, .E, .I, .E,
      .E, .E, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .H, .O, .O, .H, .O, .H, .H, .H, .O,
      .E, .E, .I, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .H, .O, .H, .H, .H, .O,
      .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .O, .E, .E, .I, .D, .D,
      .O, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node5_89 : Ready 512 26244 9691 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .I, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H,
      .O, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_170 : Ready 512 26244 18439 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .E, .E, .I,
      .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node4_8 : Ready 512 8748 943 :=
  split node5_8 node5_89 node5_170

private theorem node5_35 : Ready 512 26244 3859 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .H, .O,
      .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_116 : Ready 512 26244 12607 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .E, .E,
      .I, .D, .O, .O, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_197 : Ready 512 78732 21355 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .I, .E, .I,
      .I, .D, .O, .H, .O, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .H, .H, .H, .H, .H,
      .H, .O]
    (by decide +kernel)

private theorem node6_440 : Ready 512 78732 47599 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O, .E, .E, .I,
      .D, .O, .O, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_683 : Ready 512 78732 73843 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .I, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H,
      .O, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_197 : Ready 512 26244 21355 :=
  split node6_197 node6_440 node6_683

private theorem node4_35 : Ready 512 8748 3859 :=
  split node5_35 node5_116 node5_197

private theorem node4_62 : Ready 512 8748 6775 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .I, .D,
      .O, .H, .H, .H, .H, .O, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node3_8 : Ready 512 2916 943 :=
  split node4_8 node4_35 node4_62

private theorem node3_17 : Ready 512 2916 1915 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O,
      .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node3_26 : Ready 512 2916 2887 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .H, .O, .O, .E, .E, .E, .E, .I,
      .E, .I, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E,
      .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node2_8 : Ready 512 972 943 :=
  split node3_8 node3_17 node3_26

private theorem node1_2 : Ready 512 324 295 :=
  split node2_2 node2_5 node2_8

theorem all : Ready 512 108 79 :=
  split node1_0 node1_1 node1_2

#print axioms all
end Row9_79

namespace Row9_25

private theorem node1_0 : Ready 512 324 25 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O]
    (by decide +kernel)

private theorem node5_1 : Ready 512 26244 133 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H,
      .H, .O, .H, .O, .O, .H, .H, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node5_82 : Ready 512 26244 8881 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .D, .D, .D, .O, .H, .O, .O, .H, .H, .H,
      .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node5_163 : Ready 512 26244 17629 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .O,
      .O, .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .I, .E, .E, .I, .I, .E, .E, .E, .E, .E, .I, .E,
      .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .O, .O, .O, .O, .H, .H, .I,
      .E]
    (by decide +kernel)

private theorem node4_1 : Ready 512 8748 133 :=
  split node5_1 node5_82 node5_163

private theorem node4_28 : Ready 512 8748 3049 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .I, .D, .O,
      .H, .H, .H, .O, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node4_55 : Ready 512 8748 5965 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .O, .O, .H, .H,
      .I, .E]
    (by decide +kernel)

private theorem node3_1 : Ready 512 2916 133 :=
  split node4_1 node4_28 node4_55

private theorem node3_10 : Ready 512 2916 1105 :=
  leaf
    [.E, .E, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node3_19 : Ready 512 2916 2077 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node2_1 : Ready 512 972 133 :=
  split node3_1 node3_10 node3_19

private theorem node3_4 : Ready 512 2916 457 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O,
      .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node4_13 : Ready 512 8748 1429 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O,
      .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node4_40 : Ready 512 8748 4345 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .H, .H, .O, .O, .O,
      .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node5_67 : Ready 512 26244 7261 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .H, .O, .O,
      .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_148 : Ready 512 78732 16009 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .H, .O,
      .O, .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .I, .I, .E, .I, .E, .I, .I, .I, .E, .E, .E, .E,
      .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H, .H, .H, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node6_391 : Ready 512 78732 42253 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O,
      .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .O, .O,
      .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .E,
      .I, .E, .I, .I, .I, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .O, .O, .O, .O, .H, .O, .H,
      .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_634 : Ready 512 78732 68497 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O,
      .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O,
      .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_148 : Ready 512 26244 16009 :=
  split node6_148 node6_391 node6_634

private theorem node7_229 : Ready 512 236196 24757 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .H, .O,
      .O, .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .I, .I, .E, .E, .E, .I, .I, .I, .E, .E, .I, .E,
      .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .H, .O, .O, .O, .O, .O, .H, .O, .H,
      .H, .H, .H, .H, .H, .I, .E, .I, .E, .I, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H,
      .H, .H, .O, .O, .H, .H, .H, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node7_958 : Ready 512 236196 103489 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .O,
      .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node8_1687 : Ready 512 708588 182221 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .I, .E, .I, .I, .E, .I, .E, .E, .I, .I, .I, .D, .O,
      .H, .H, .O, .O, .O, .O, .O, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .D, .D, .D, .D, .D, .D]
    (by decide +kernel)

private theorem node8_3874 : Ready 512 708588 418417 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O,
      .O, .O, .O, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node9_6061 : Ready 512 2125764 654613 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .E, .I, .I, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O,
      .O, .O, .O, .O, .O, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node9_12622 : Ready 512 2125764 1363201 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .I, .E, .I, .I, .I, .E, .E, .I, .I, .D,
      .O, .H, .O, .H, .H, .H, .H, .O, .O, .O, .O, .O, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .D,
      .D, .D, .D, .D, .D]
    (by decide +kernel)

private theorem node9_19183 : Ready 512 2125764 2071789 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .H, .O,
      .O, .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .I, .I, .E, .E, .E, .I, .I, .I, .E, .E, .I, .E,
      .E, .E, .I, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .O, .O, .H, .H, .H, .O, .O,
      .O, .O, .O, .H, .O, .H, .H, .H, .H, .H, .H, .I, .E, .I, .E, .I, .E, .E, .I, .E, .E, .E, .E, .I, .E,
      .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .H, .H, .H, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node8_6061 : Ready 512 708588 654613 :=
  split node9_6061 node9_12622 node9_19183

private theorem node7_1687 : Ready 512 236196 182221 :=
  split node8_1687 node8_3874 node8_6061

private theorem node6_229 : Ready 512 78732 24757 :=
  split node7_229 node7_958 node7_1687

private theorem node6_472 : Ready 512 78732 51001 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .O, .H,
      .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_715 : Ready 512 78732 77245 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .I, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O,
      .O, .O, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_229 : Ready 512 26244 24757 :=
  split node6_229 node6_472 node6_715

private theorem node4_67 : Ready 512 8748 7261 :=
  split node5_67 node5_148 node5_229

private theorem node3_13 : Ready 512 2916 1429 :=
  split node4_13 node4_40 node4_67

private theorem node4_22 : Ready 512 8748 2401 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .I, .D,
      .O, .H, .H, .H, .H, .O, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node4_49 : Ready 512 8748 5317 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .O,
      .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .E, .E, .I, .E, .E, .I, .I, .D, .D, .O, .O, .H,
      .O, .O, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .D, .O, .E, .E, .I, .E,
      .E, .E, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .H, .O, .O, .H, .O, .H, .H, .H, .O,
      .E, .E, .I, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .H, .O, .H, .H, .H, .O,
      .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_76 : Ready 512 78732 8233 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O, .H, .H, .H,
      .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_319 : Ready 512 78732 34477 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .I, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H,
      .O, .H, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_562 : Ready 512 78732 60721 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .I, .E, .I,
      .I, .D, .O, .H, .O, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .H, .H, .H, .H, .H,
      .H, .O]
    (by decide +kernel)

private theorem node5_76 : Ready 512 26244 8233 :=
  split node6_76 node6_319 node6_562

private theorem node5_157 : Ready 512 26244 16981 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .H, .O,
      .H, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node5_238 : Ready 512 26244 25729 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .H, .H,
      .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node4_76 : Ready 512 8748 8233 :=
  split node5_76 node5_157 node5_238

private theorem node3_22 : Ready 512 2916 2401 :=
  split node4_22 node4_49 node4_76

private theorem node2_4 : Ready 512 972 457 :=
  split node3_4 node3_13 node3_22

private theorem node6_7 : Ready 512 78732 781 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O, .O, .H, .H, .O,
      .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_250 : Ready 512 78732 27025 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O,
      .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .H, .O, .H,
      .H, .H, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_493 : Ready 512 78732 53269 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O, .O, .H, .O, .E,
      .E, .I, .I, .E, .E, .I, .E, .I, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .H,
      .H, .O, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_7 : Ready 512 26244 781 :=
  split node6_7 node6_250 node6_493

private theorem node5_88 : Ready 512 26244 9529 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .O, .H, .H,
      .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node7_169 : Ready 512 236196 18277 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O,
      .O, .O, .H, .H, .O, .O, .H, .H, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node7_898 : Ready 512 236196 97009 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .I, .E, .E, .E, .E, .E,
      .I, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .H, .H, .O, .H, .H, .O, .H, .O, .H, .H, .H,
      .H, .O]
    (by decide +kernel)

private theorem node7_1627 : Ready 512 236196 175741 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H,
      .H, .H, .O, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_169 : Ready 512 78732 18277 :=
  split node7_169 node7_898 node7_1627

private theorem node6_412 : Ready 512 78732 44521 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .O,
      .O, .H, .H, .O, .O, .H, .H, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_655 : Ready 512 78732 70765 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .D, .D, .O, .H, .O, .O, .H,
      .O, .H, .H, .H, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node5_169 : Ready 512 26244 18277 :=
  split node6_169 node6_412 node6_655

private theorem node4_7 : Ready 512 8748 781 :=
  split node5_7 node5_88 node5_169

private theorem node5_34 : Ready 512 26244 3697 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .D, .D, .O, .H, .O, .O, .O, .H, .H, .O, .O, .O, .H, .H,
      .I, .E]
    (by decide +kernel)

private theorem node5_115 : Ready 512 26244 12445 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H,
      .H, .H, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_196 : Ready 512 78732 21193 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O,
      .O, .H, .H, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_439 : Ready 512 78732 47437 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .H,
      .H, .O, .O, .H, .H, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_682 : Ready 512 78732 73681 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I,
      .I, .I, .D, .O, .H, .H, .H, .O, .O, .O, .H, .H, .H, .H, .H, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node5_196 : Ready 512 26244 21193 :=
  split node6_196 node6_439 node6_682

private theorem node4_34 : Ready 512 8748 3697 :=
  split node5_34 node5_115 node5_196

private theorem node4_61 : Ready 512 8748 6613 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .D, .D, .O, .H, .O, .O, .H, .O, .H, .H, .H,
      .H, .O]
    (by decide +kernel)

private theorem node3_7 : Ready 512 2916 781 :=
  split node4_7 node4_34 node4_61

private theorem node5_16 : Ready 512 26244 1753 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .I, .E, .E, .E, .E, .E,
      .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_97 : Ready 512 78732 10501 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .H, .O,
      .O, .O, .H, .H, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_340 : Ready 512 78732 36745 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .H, .H, .H, .O, .H, .O, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_583 : Ready 512 236196 62989 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .E, .I,
      .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .O, .H, .O, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_1312 : Ready 512 236196 141721 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .I, .E, .E, .I, .I,
      .I, .D, .O, .H, .H, .O, .O, .O, .O, .O, .O, .H, .H, .O, .E, .E, .I, .D, .D, .D, .D, .D, .D, .O, .H,
      .H, .H]
    (by decide +kernel)

private theorem node7_2041 : Ready 512 236196 220453 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E,
      .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .H, .O, .O, .H, .H, .H, .H, .H,
      .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_583 : Ready 512 78732 62989 :=
  split node7_583 node7_1312 node7_2041

private theorem node5_97 : Ready 512 26244 10501 :=
  split node6_97 node6_340 node6_583

private theorem node5_178 : Ready 512 26244 19249 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O, .H,
      .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node4_16 : Ready 512 8748 1753 :=
  split node5_16 node5_97 node5_178

private theorem node4_43 : Ready 512 8748 4669 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E,
      .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node4_70 : Ready 512 8748 7585 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O,
      .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node3_16 : Ready 512 2916 1753 :=
  split node4_16 node4_43 node4_70

private theorem node3_25 : Ready 512 2916 2725 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node2_7 : Ready 512 972 781 :=
  split node3_7 node3_16 node3_25

private theorem node1_1 : Ready 512 324 133 :=
  split node2_1 node2_4 node2_7

private theorem node5_2 : Ready 512 26244 241 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .H, .O, .O, .H,
      .O, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H,
      .O, .H, .H, .H, .H, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .I, .E,
      .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .O, .H, .O, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I,
      .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node5_83 : Ready 512 26244 8989 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .E, .I, .I,
      .D, .O, .H, .O, .O, .O, .H, .H, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_164 : Ready 512 26244 17737 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H,
      .H, .H, .I, .I, .D]
    (by decide +kernel)

private theorem node4_2 : Ready 512 8748 241 :=
  split node5_2 node5_83 node5_164

private theorem node4_29 : Ready 512 8748 3157 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .E, .E, .I,
      .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_56 : Ready 512 78732 6073 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O,
      .O, .H, .O, .H, .H, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_299 : Ready 512 78732 32317 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .D, .D, .D, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I,
      .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_542 : Ready 512 78732 58561 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .E, .I, .E, .I,
      .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E,
      .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node5_56 : Ready 512 26244 6073 :=
  split node6_56 node6_299 node6_542

private theorem node5_137 : Ready 512 26244 14821 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .O, .H, .O,
      .O, .H, .H, .H, .H, .H, .O, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .I, .I, .E, .E, .E, .I, .E, .E,
      .I, .D, .O, .O, .O, .O, .H, .O, .H, .H, .H, .H, .H, .H, .I, .E, .I, .E, .I, .I, .E, .I, .E, .E, .I,
      .I, .D, .O, .H, .O, .H, .H, .O, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_218 : Ready 512 78732 23569 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O,
      .O, .H, .H, .H, .O, .H, .H, .O, .H, .H, .I, .E, .I, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .I, .I,
      .D, .O, .H, .O, .O, .H, .H, .H, .H, .O, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_461 : Ready 512 78732 49813 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O,
      .O, .H, .H, .H, .O, .H, .H, .O, .H, .H, .I, .E, .I, .E, .I, .I, .E, .I, .I, .E, .E, .E, .I, .E, .E,
      .I, .D, .O, .O, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node6_704 : Ready 512 78732 76057 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O, .O,
      .H, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .I, .E, .I, .E, .E, .I, .E, .I, .I, .D, .D, .O, .O,
      .H, .H, .O, .H, .O, .H, .H, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node5_218 : Ready 512 26244 23569 :=
  split node6_218 node6_461 node6_704

private theorem node4_56 : Ready 512 8748 6073 :=
  split node5_56 node5_137 node5_218

private theorem node3_2 : Ready 512 2916 241 :=
  split node4_2 node4_29 node4_56

private theorem node3_11 : Ready 512 2916 1213 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_20 : Ready 512 78732 2185 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .E, .E, .E, .E,
      .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_263 : Ready 512 78732 28429 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .O,
      .H, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H,
      .O, .H, .H, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_506 : Ready 512 78732 54673 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O,
      .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .H, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H,
      .H, .H, .O, .H, .H, .H, .H, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node5_20 : Ready 512 26244 2185 :=
  split node6_20 node6_263 node6_506

private theorem node6_101 : Ready 512 78732 10933 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .O, .E, .E, .I,
      .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O, .O, .O, .O, .H,
      .H, .I, .E]
    (by decide +kernel)

private theorem node8_344 : Ready 512 708588 37177 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .H, .O, .O, .H,
      .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H,
      .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node8_2531 : Ready 512 708588 273373 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O,
      .O, .H, .O, .H, .O, .O, .H, .H, .H, .O, .H, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I,
      .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node8_4718 : Ready 512 708588 509569 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .I, .E, .I, .D, .D, .O, .H, .O, .E, .E, .I, .E, .E,
      .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .H, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E,
      .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .H,
      .H]
    (by decide +kernel)

private theorem node7_344 : Ready 512 236196 37177 :=
  split node8_344 node8_2531 node8_4718

private theorem node7_1073 : Ready 512 236196 115909 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H,
      .O, .H, .H, .H, .H, .I, .I, .D]
    (by decide +kernel)

private theorem node7_1802 : Ready 512 236196 194641 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O,
      .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node6_344 : Ready 512 78732 37177 :=
  split node7_344 node7_1073 node7_1802

private theorem node6_587 : Ready 512 78732 63421 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .O, .E,
      .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .H, .H, .H, .H, .H, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E,
      .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node5_101 : Ready 512 26244 10933 :=
  split node6_101 node6_344 node6_587

private theorem node6_182 : Ready 512 78732 19681 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .I, .E, .E,
      .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_425 : Ready 512 236196 45925 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O,
      .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node7_1154 : Ready 512 236196 124657 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O,
      .O, .H, .H, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .E, .I, .I, .E, .E, .I,
      .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node8_1883 : Ready 512 708588 203389 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .E, .I, .I, .D, .D, .O, .O,
      .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .I, .I, .I, .I, .I]
    (by decide +kernel)

private theorem node8_4070 : Ready 512 708588 439585 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .D, .D, .O, .H, .H,
      .O, .O, .O, .O, .O, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .I, .I, .I, .I, .I, .I, .I, .D]
    (by decide +kernel)

private theorem node8_6257 : Ready 512 708588 675781 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O,
      .H, .O, .H, .O, .O, .H, .O, .H, .O, .O, .H, .H, .H, .O, .H, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I,
      .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node7_1883 : Ready 512 236196 203389 :=
  split node8_1883 node8_4070 node8_6257

private theorem node6_425 : Ready 512 78732 45925 :=
  split node7_425 node7_1154 node7_1883

private theorem node7_668 : Ready 512 236196 72169 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O,
      .O, .E, .E, .I, .D, .O, .E, .E, .I, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .H, .O, .O, .E, .E, .E,
      .E, .I, .E, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H,
      .H, .H, .H]
    (by decide +kernel)

private theorem node7_1397 : Ready 512 236196 150901 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node7_2126 : Ready 512 236196 229633 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H,
      .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H,
      .H, .O, .H, .H, .H, .H, .I, .I, .I, .I, .I]
    (by decide +kernel)

private theorem node6_668 : Ready 512 78732 72169 :=
  split node7_668 node7_1397 node7_2126

private theorem node5_182 : Ready 512 26244 19681 :=
  split node6_182 node6_425 node6_668

private theorem node4_20 : Ready 512 8748 2185 :=
  split node5_20 node5_101 node5_182

private theorem node5_47 : Ready 512 26244 5101 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .O,
      .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node5_128 : Ready 512 26244 13849 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .I, .E, .I,
      .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_209 : Ready 512 26244 22597 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H,
      .O, .O, .H, .H, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .I, .I, .D,
      .O, .H, .H, .O, .O, .H, .H, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .O, .O, .O,
      .H, .H, .I, .E]
    (by decide +kernel)

private theorem node4_47 : Ready 512 8748 5101 :=
  split node5_47 node5_128 node5_209

private theorem node5_74 : Ready 512 26244 8017 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H,
      .O, .O, .O, .H, .H, .H, .H, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .E, .E, .E, .I, .E, .E, .I, .D,
      .O, .O, .O, .O, .H, .O, .H, .H, .H, .H, .H, .H, .I, .E, .E, .E, .I, .I, .E, .E, .I, .E, .I, .E, .I,
      .D, .O, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .H,
      .O, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node5_155 : Ready 512 26244 16765 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .E, .I, .I, .D, .O,
      .H, .O, .H, .H, .H, .H, .H, .O, .O, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E,
      .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .E,
      .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E,
      .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_236 : Ready 512 78732 25513 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .E, .E, .I,
      .D, .O, .O, .O, .O, .H, .O, .H, .H, .H, .H, .H, .H, .I, .E, .E, .E, .I, .I, .E, .E, .I, .E, .I, .E,
      .I, .D, .O, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .E, .E, .I, .E,
      .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node6_479 : Ready 512 78732 51757 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .E, .E,
      .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .E, .E,
      .I, .E, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .O, .H, .H, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I,
      .I, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O, .O, .O, .H, .H,
      .I, .E]
    (by decide +kernel)

private theorem node7_722 : Ready 512 236196 78001 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .D, .D, .D, .O, .H, .H, .O, .O, .O,
      .H, .O, .O, .E, .E, .I, .D, .D, .D, .D, .O, .H, .H]
    (by decide +kernel)

private theorem node7_1451 : Ready 512 236196 156733 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .E, .E, .E, .E, .I, .E, .I, .I,
      .I, .I, .D, .O, .H, .H, .H, .O, .O, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_2180 : Ready 512 236196 235465 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I,
      .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H]
    (by decide +kernel)

private theorem node6_722 : Ready 512 78732 78001 :=
  split node7_722 node7_1451 node7_2180

private theorem node5_236 : Ready 512 26244 25513 :=
  split node6_236 node6_479 node6_722

private theorem node4_74 : Ready 512 8748 8017 :=
  split node5_74 node5_155 node5_236

private theorem node3_20 : Ready 512 2916 2185 :=
  split node4_20 node4_47 node4_74

private theorem node2_2 : Ready 512 972 241 :=
  split node3_2 node3_11 node3_20

private theorem node4_5 : Ready 512 8748 565 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .O, .O, .E,
      .E, .I, .D, .D, .O, .H, .H, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node5_32 : Ready 512 26244 3481 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .E, .E,
      .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .H, .H, .I, .E, .E, .E, .I, .E, .I, .I, .E, .E, .E, .I,
      .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H, .H, .O, .O, .O, .O,
      .H, .H, .I, .E]
    (by decide +kernel)

private theorem node5_113 : Ready 512 26244 12229 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .H, .O, .H,
      .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_194 : Ready 512 78732 20977 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .O,
      .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_437 : Ready 512 78732 47221 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O,
      .O, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .D, .D, .D, .D, .O, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node8_680 : Ready 512 708588 73465 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .E, .E, .I, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O,
      .O, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .D, .D, .D, .D]
    (by decide +kernel)

private theorem node8_2867 : Ready 512 708588 309661 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .E, .E, .E, .E, .I, .E,
      .I, .I, .I, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O, .H, .O, .H, .H, .O, .H, .O, .O, .H, .H, .H,
      .H, .H, .H, .O]
    (by decide +kernel)

private theorem node8_5054 : Ready 512 708588 545857 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .I, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H,
      .H, .O, .O, .O, .O, .O, .O, .O, .O, .H, .H, .O, .E, .E, .I, .D, .D, .D, .D, .D, .D, .D, .D]
    (by decide +kernel)

private theorem node7_680 : Ready 512 236196 73465 :=
  split node8_680 node8_2867 node8_5054

private theorem node7_1409 : Ready 512 236196 152197 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O,
      .O, .H, .O, .O, .E, .E, .I, .D, .D, .D, .D, .O, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node7_2138 : Ready 512 236196 230929 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .I, .E, .E, .E, .I, .E, .I, .I, .I, .E, .I, .D, .O,
      .O, .H, .H, .H, .O, .H, .O, .H, .H, .I, .D, .O, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_680 : Ready 512 78732 73465 :=
  split node7_680 node7_1409 node7_2138

private theorem node5_194 : Ready 512 26244 20977 :=
  split node6_194 node6_437 node6_680

private theorem node4_32 : Ready 512 8748 3481 :=
  split node5_32 node5_113 node5_194

private theorem node4_59 : Ready 512 8748 6397 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .O,
      .E, .E, .I, .D, .D, .O, .H, .H, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node3_5 : Ready 512 2916 565 :=
  split node4_5 node4_32 node4_59

private theorem node5_14 : Ready 512 26244 1537 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .E, .E, .E, .E, .I, .E,
      .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_95 : Ready 512 26244 10285 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H,
      .O, .H, .H, .H, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .D, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node5_176 : Ready 512 26244 19033 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E,
      .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node4_14 : Ready 512 8748 1537 :=
  split node5_14 node5_95 node5_176

private theorem node4_41 : Ready 512 8748 4453 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .H, .O, .O, .O, .O, .H,
      .H, .I, .E]
    (by decide +kernel)

private theorem node4_68 : Ready 512 8748 7369 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .I, .D,
      .O, .H, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node3_14 : Ready 512 2916 1537 :=
  split node4_14 node4_41 node4_68

private theorem node6_23 : Ready 512 78732 2509 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .D, .D, .O, .H, .O, .O, .H,
      .H, .H, .H, .O, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node8_266 : Ready 512 708588 28753 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .I, .I, .I, .E, .I, .I, .D,
      .D, .O, .O, .H, .H, .H, .O, .O, .O, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node8_2453 : Ready 512 708588 264949 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .H, .H, .H, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node8_4640 : Ready 512 708588 501145 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .E, .I, .I, .E, .E, .I,
      .E, .I, .D, .D, .O, .H, .O, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .H, .O, .O,
      .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_266 : Ready 512 236196 28753 :=
  split node8_266 node8_2453 node8_4640

private theorem node7_995 : Ready 512 236196 107485 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .E, .I, .I, .E, .I, .D,
      .O, .O, .H, .H, .O, .O, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_1724 : Ready 512 236196 186217 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H,
      .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .D, .O, .O,
      .H, .O, .E, .E, .I, .I, .I, .E, .I, .E, .E, .E, .E, .E, .I, .I, .I, .I, .I, .E, .E, .I, .I, .D, .O,
      .H, .O, .H, .H, .H, .H, .H, .H, .O, .H, .O, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O,
      .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node6_266 : Ready 512 78732 28753 :=
  split node7_266 node7_995 node7_1724

private theorem node6_509 : Ready 512 78732 54997 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H,
      .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .D, .O, .O,
      .H, .O, .E, .E, .I, .I, .I, .E, .I, .E, .E, .E, .I, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H,
      .O, .H, .O, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node5_23 : Ready 512 26244 2509 :=
  split node6_23 node6_266 node6_509

private theorem node6_104 : Ready 512 78732 11257 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .I, .E, .I, .E, .E, .E,
      .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H,
      .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node8_347 : Ready 512 708588 37501 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .I, .I, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H,
      .O, .O, .O, .H, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .E,
      .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .O, .H, .H, .O, .O, .O, .O,
      .H, .H, .I, .E]
    (by decide +kernel)

private theorem node8_2534 : Ready 512 708588 273697 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .E, .I, .E, .I, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O,
      .O, .H, .O, .O, .O, .H, .O, .H, .O, .H, .H, .O, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .D,
      .O, .E, .E, .I, .E, .I, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O,
      .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node8_4721 : Ready 512 708588 509893 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .I, .I, .E, .E, .E, .I, .I, .D, .D, .D, .O, .H, .O, .O,
      .H, .O, .O, .H, .H, .H, .H, .O, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node7_347 : Ready 512 236196 37501 :=
  split node8_347 node8_2534 node8_4721

private theorem node7_1076 : Ready 512 236196 116233 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O,
      .O, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node8_1805 : Ready 512 708588 194965 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H,
      .H, .H, .O, .O, .H, .O, .O, .H, .H, .H, .H, .O, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node8_3992 : Ready 512 708588 431161 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H,
      .H, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .D, .D, .O, .H, .H]
    (by decide +kernel)

private theorem node8_6179 : Ready 512 708588 667357 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .E, .I, .E, .E, .I, .I,
      .I, .D, .O, .H, .H, .O, .O, .O, .O, .O, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_1805 : Ready 512 236196 194965 :=
  split node8_1805 node8_3992 node8_6179

private theorem node6_347 : Ready 512 78732 37501 :=
  split node7_347 node7_1076 node7_1805

private theorem node6_590 : Ready 512 78732 63745 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .E, .I, .I, .I, .D, .O,
      .H, .H, .O, .O, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_104 : Ready 512 26244 11257 :=
  split node6_104 node6_347 node6_590

private theorem node5_185 : Ready 512 26244 20005 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I, .D, .D, .O, .H, .O, .H, .H, .O, .H, .H, .O, .O, .O,
      .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node4_23 : Ready 512 8748 2509 :=
  split node5_23 node5_104 node5_185

private theorem node4_50 : Ready 512 8748 5425 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node4_77 : Ready 512 8748 8341 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H,
      .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .O, .H, .H, .I, .E]
    (by decide +kernel)

private theorem node3_23 : Ready 512 2916 2509 :=
  split node4_23 node4_50 node4_77

private theorem node2_5 : Ready 512 972 565 :=
  split node3_5 node3_14 node3_23

private theorem node2_8 : Ready 512 972 889 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O,
      .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node1_2 : Ready 512 324 241 :=
  split node2_2 node2_5 node2_8

theorem all : Ready 512 108 25 :=
  split node1_0 node1_1 node1_2

#print axioms all
end Row9_25

namespace Row9_52

private theorem node4_0 : Ready 512 4374 52 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I,
      .E, .E, .E, .I, .I, .D, .D, .D, .O, .H, .O, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node4_27 : Ready 512 4374 1510 :=
  leaf
    [.H, .I, .I, .I, .E, .I, .D]
    (by decide +kernel)

private theorem node5_54 : Ready 512 13122 2968 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .O,
      .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .H, .O, .H, .H,
      .H, .H, .O]
    (by decide +kernel)

private theorem node6_135 : Ready 512 39366 7342 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O,
      .O, .O, .H, .H, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node6_378 : Ready 512 39366 20464 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .D, .D, .O, .H, .O, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem node6_621 : Ready 512 39366 33586 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I,
      .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I,
      .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .H, .H, .O, .O, .H, .O, .H, .H, .H,
      .H, .O]
    (by decide +kernel)

private theorem node5_135 : Ready 512 13122 7342 :=
  split node6_135 node6_378 node6_621

private theorem node5_216 : Ready 512 13122 11716 :=
  leaf
    [.H, .I, .I, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem node4_54 : Ready 512 4374 2968 :=
  split node5_54 node5_135 node5_216

private theorem node3_0 : Ready 512 1458 52 :=
  split node4_0 node4_27 node4_54

private theorem node6_9 : Ready 512 39366 538 :=
  leaf
    [.H, .I, .I, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .O, .H, .H, .H,
      .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem node6_252 : Ready 512 39366 13660 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .D, .O, .H,
      .H, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem node6_495 : Ready 512 39366 26782 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I,
      .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O,
      .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .I]
    (by decide +kernel)

private theorem node5_9 : Ready 512 13122 538 :=
  split node6_9 node6_252 node6_495

private theorem node5_90 : Ready 512 13122 4912 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .O, .O, .H, .H,
      .O, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O,
      .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_171 : Ready 512 13122 9286 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O,
      .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem node4_9 : Ready 512 4374 538 :=
  split node5_9 node5_90 node5_171

private theorem node5_36 : Ready 512 13122 1996 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .D, .D, .D,
      .O, .H, .H, .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem node5_117 : Ready 512 13122 6370 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .I, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .H, .O, .O, .E, .E, .E, .E, .I,
      .E, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .I, .D, .O, .H,
      .O, .H, .O, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem node5_198 : Ready 512 13122 10744 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E,
      .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node4_36 : Ready 512 4374 1996 :=
  split node5_36 node5_117 node5_198

private theorem node4_63 : Ready 512 4374 3454 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .I]
    (by decide +kernel)

private theorem node3_9 : Ready 512 1458 538 :=
  split node4_9 node4_36 node4_63

private theorem node5_18 : Ready 512 13122 1024 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .H, .O, .O,
      .O, .H, .H, .O, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H,
      .O, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node5_99 : Ready 512 13122 5398 :=
  leaf
    [.H, .I, .I, .E, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem node6_180 : Ready 512 39366 9772 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H,
      .H, .H, .O, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D,
      .D, .O, .H, .H, .H, .O, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node6_423 : Ready 512 39366 22894 :=
  leaf
    [.H, .I, .I, .I, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H,
      .O, .H, .H, .O, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .D, .O, .E, .E, .E, .E, .I, .I, .D, .D, .O,
      .O, .H, .O, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem node6_666 : Ready 512 39366 36016 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H,
      .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node5_180 : Ready 512 13122 9772 :=
  split node6_180 node6_423 node6_666

private theorem node4_18 : Ready 512 4374 1024 :=
  split node5_18 node5_99 node5_180

private theorem node4_45 : Ready 512 4374 2482 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .O, .H, .O, .H,
      .O, .H, .H, .H, .H, .I, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D,
      .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node5_72 : Ready 512 13122 3940 :=
  leaf
    [.H, .I, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H, .O, .H,
      .O, .H, .O, .H, .H, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .H, .I,
      .I]
    (by decide +kernel)

private theorem node6_153 : Ready 512 39366 8314 :=
  leaf
    [.H, .I, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .H, .O, .H, .O, .O, .H, .O, .H, .O, .H, .O, .H, .H, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .D, .O,
      .O, .H, .O, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem node6_396 : Ready 512 39366 21436 :=
  leaf
    [.H, .I, .I, .E, .E, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem node7_639 : Ready 512 118098 34558 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .O,
      .H, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .E,
      .I, .D, .O, .O, .H, .H, .H, .H, .O, .O, .H, .O, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node7_1368 : Ready 512 118098 73924 :=
  leaf
    [.H, .I, .I, .I, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O,
      .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .H, .O, .O, .H, .H, .O, .E, .E, .I, .D, .O,
      .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem node7_2097 : Ready 512 118098 113290 :=
  leaf
    [.H, .I, .I, .E, .E, .I, .E, .E, .I, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .H,
      .O, .H, .H, .I]
    (by decide +kernel)

private theorem node6_639 : Ready 512 39366 34558 :=
  split node7_639 node7_1368 node7_2097

private theorem node5_153 : Ready 512 13122 8314 :=
  split node6_153 node6_396 node6_639

private theorem node5_234 : Ready 512 13122 12688 :=
  leaf
    [.H, .I, .I, .I, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I,
      .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem node4_72 : Ready 512 4374 3940 :=
  split node5_72 node5_153 node5_234

private theorem node3_18 : Ready 512 1458 1024 :=
  split node4_18 node4_45 node4_72

private theorem node2_0 : Ready 512 486 52 :=
  split node3_0 node3_9 node3_18

private theorem node2_3 : Ready 512 486 214 :=
  leaf
    [.H, .I, .E, .E, .I, .D, .O, .O, .O]
    (by decide +kernel)

private theorem node4_6 : Ready 512 4374 376 :=
  leaf
    [.E, .E, .E, .I, .E, .I, .D, .D, .D, .O, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node5_33 : Ready 512 13122 1834 :=
  leaf
    [.H, .I, .I, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H,
      .O, .H, .O, .H, .O, .H, .H, .I, .D, .D, .O, .E, .E, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O,
      .O, .H, .O, .H, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .I, .I, .D, .D, .O, .O,
      .H, .H, .O, .O, .H, .O, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem node5_114 : Ready 512 13122 6208 :=
  leaf
    [.H, .I, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H]
    (by decide +kernel)

private theorem node5_195 : Ready 512 13122 10582 :=
  leaf
    [.E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .O,
      .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .I,
      .D, .O, .H, .O, .H, .H, .H, .O, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node4_33 : Ready 512 4374 1834 :=
  split node5_33 node5_114 node5_195

private theorem node6_60 : Ready 512 39366 3292 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O,
      .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H, .H, .O, .O, .H, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node6_303 : Ready 512 39366 16414 :=
  leaf
    [.E, .E, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D,
      .O, .H, .O, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H,
      .O, .O, .H, .O, .H, .H, .H, .H, .I, .E, .E, .I, .E, .I, .D, .D, .D, .O, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_546 : Ready 512 39366 29536 :=
  leaf
    [.E, .E, .E, .I, .E, .I, .D, .D, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .E, .I, .D, .D, .O, .H,
      .H, .O, .H, .O, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node5_60 : Ready 512 13122 3292 :=
  split node6_60 node6_303 node6_546

private theorem node5_141 : Ready 512 13122 7666 :=
  leaf
    [.H, .I, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H,
      .O, .H, .O, .H, .O, .H, .H, .I, .D, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H,
      .O, .H, .O, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem node5_222 : Ready 512 13122 12040 :=
  leaf
    [.E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .O,
      .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node4_60 : Ready 512 4374 3292 :=
  split node5_60 node5_141 node5_222

private theorem node3_6 : Ready 512 1458 376 :=
  split node4_6 node4_33 node4_60

private theorem node4_15 : Ready 512 4374 862 :=
  leaf
    [.E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .E,
      .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .O, .H, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node4_42 : Ready 512 4374 2320 :=
  leaf
    [.H, .I, .I, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem node4_69 : Ready 512 4374 3778 :=
  leaf
    [.E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .O,
      .H, .O, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node3_15 : Ready 512 1458 862 :=
  split node4_15 node4_42 node4_69

private theorem node3_24 : Ready 512 1458 1348 :=
  leaf
    [.E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .D,
      .O, .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node2_6 : Ready 512 486 376 :=
  split node3_6 node3_15 node3_24

private theorem node1_0 : Ready 512 162 52 :=
  split node2_0 node2_3 node2_6

private theorem node4_1 : Ready 512 4374 106 :=
  leaf
    [.H, .I, .I, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .O]
    (by decide +kernel)

private theorem node7_28 : Ready 512 118098 1564 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O,
      .O, .H, .H, .H, .H, .O, .H, .O, .O, .O]
    (by decide +kernel)

private theorem node7_757 : Ready 512 118098 40930 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .I, .I, .E, .I, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O,
      .O, .H, .O, .H, .O, .H, .H, .H, .H, .I, .I, .E, .I, .E, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E,
      .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .H, .O, .H, .O, .O, .H, .H, .O, .O, .H, .H, .O, .E,
      .E, .E, .E, .I, .E, .I, .E, .I, .E, .I, .I, .D, .D, .D, .O, .H, .O, .H, .H, .H, .O, .H, .O, .H, .H,
      .H, .H, .I, .I]
    (by decide +kernel)

private theorem node7_1486 : Ready 512 118098 80296 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .E, .E, .I, .I, .E,
      .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .H,
      .H, .H, .H, .H, .I, .I, .I, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_28 : Ready 512 39366 1564 :=
  split node7_28 node7_757 node7_1486

private theorem node6_271 : Ready 512 39366 14686 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .O, .H, .O, .O,
      .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O]
    (by decide +kernel)

private theorem node6_514 : Ready 512 39366 27808 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I,
      .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .H, .H, .O, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node5_28 : Ready 512 13122 1564 :=
  split node6_28 node6_271 node6_514

private theorem node5_109 : Ready 512 13122 5938 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .O, .O, .H, .H, .O, .E,
      .E, .I, .D, .D, .O, .H, .H, .O]
    (by decide +kernel)

private theorem node5_190 : Ready 512 13122 10312 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .O, .O]
    (by decide +kernel)

private theorem node4_28 : Ready 512 4374 1564 :=
  split node5_28 node5_109 node5_190

private theorem node5_55 : Ready 512 13122 3022 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I,
      .I, .D, .O, .H, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .O, .H, .H, .O, .E,
      .E, .I, .D, .D, .O, .H, .H, .O]
    (by decide +kernel)

private theorem node5_136 : Ready 512 13122 7396 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .H, .O, .O, .O,
      .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O]
    (by decide +kernel)

private theorem node5_217 : Ready 512 13122 11770 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H,
      .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H, .H, .O, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node4_55 : Ready 512 4374 3022 :=
  split node5_55 node5_136 node5_217

private theorem node3_1 : Ready 512 1458 106 :=
  split node4_1 node4_28 node4_55

private theorem node4_10 : Ready 512 4374 592 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .O, .O, .O]
    (by decide +kernel)

private theorem node6_37 : Ready 512 39366 2050 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node6_280 : Ready 512 39366 15172 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .I, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .O, .O, .H, .O,
      .O, .E, .E, .I, .D, .D, .D, .D, .D]
    (by decide +kernel)

private theorem node6_523 : Ready 512 39366 28294 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I,
      .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .I, .I, .I, .I]
    (by decide +kernel)

private theorem node5_37 : Ready 512 13122 2050 :=
  split node6_37 node6_280 node6_523

private theorem node5_118 : Ready 512 13122 6424 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .I,
      .D, .O, .H, .O, .H, .H, .H, .H, .O, .H, .O, .O, .O]
    (by decide +kernel)

private theorem node5_199 : Ready 512 13122 10798 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H,
      .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .O, .O, .H, .O, .H, .O,
      .E, .E, .I, .I, .D, .O, .H, .O, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .E,
      .E, .I, .I, .E, .E, .I, .E, .E, .I, .D, .D, .D, .D, .O, .H, .H, .O, .O, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node4_37 : Ready 512 4374 2050 :=
  split node5_37 node5_118 node5_199

private theorem node4_64 : Ready 512 4374 3508 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node3_10 : Ready 512 1458 592 :=
  split node4_10 node4_37 node4_64

private theorem node3_19 : Ready 512 1458 1078 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O,
      .H, .O, .H, .H, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O]
    (by decide +kernel)

private theorem node2_1 : Ready 512 486 106 :=
  split node3_1 node3_10 node3_19

private theorem node4_4 : Ready 512 4374 268 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node4_31 : Ready 512 4374 1726 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O,
      .H, .O, .H, .H, .H, .H, .I, .I, .D, .O, .H, .H, .I, .I]
    (by decide +kernel)

private theorem node5_58 : Ready 512 13122 3184 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I,
      .D, .D, .O, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H,
      .H, .H, .H, .O, .O, .H, .H, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node6_139 : Ready 512 39366 7558 :=
  leaf
    [.H, .I, .I, .E, .E, .I, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem node6_382 : Ready 512 39366 20680 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .O,
      .H, .H, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node6_625 : Ready 512 39366 33802 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .O, .O,
      .O, .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O]
    (by decide +kernel)

private theorem node5_139 : Ready 512 13122 7558 :=
  split node6_139 node6_382 node6_625

private theorem node5_220 : Ready 512 13122 11932 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .E, .E, .I,
      .E, .I, .E, .I, .D, .D, .O, .H, .O, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .H,
      .O, .O, .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O]
    (by decide +kernel)

private theorem node4_58 : Ready 512 4374 3184 :=
  split node5_58 node5_139 node5_220

private theorem node3_4 : Ready 512 1458 268 :=
  split node4_4 node4_31 node4_58

private theorem node4_13 : Ready 512 4374 754 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O, .O, .H, .H, .O, .E, .E, .I, .D, .D,
      .O, .H, .H, .O]
    (by decide +kernel)

private theorem node5_40 : Ready 512 13122 2212 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O,
      .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E,
      .E, .I, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .O, .E, .E, .I, .D, .D, .O,
      .H, .H, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .D, .D, .O, .H, .O, .O, .O]
    (by decide +kernel)

private theorem node6_121 : Ready 512 39366 6586 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H,
      .H, .O, .H, .H, .H, .O, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node6_364 : Ready 512 39366 19708 :=
  leaf
    [.H, .I, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O,
      .H, .O, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .I, .I, .I, .D, .O, .H, .H,
      .O, .H, .H, .O, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .D, .D, .O, .H, .O, .O, .O]
    (by decide +kernel)

private theorem node6_607 : Ready 512 39366 32830 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O,
      .H, .H, .H, .O, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node5_121 : Ready 512 13122 6586 :=
  split node6_121 node6_364 node6_607

private theorem node5_202 : Ready 512 13122 10960 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .O, .O,
      .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O]
    (by decide +kernel)

private theorem node4_40 : Ready 512 4374 2212 :=
  split node5_40 node5_121 node5_202

private theorem node4_67 : Ready 512 4374 3670 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .H,
      .H, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O]
    (by decide +kernel)

private theorem node3_13 : Ready 512 1458 754 :=
  split node4_13 node4_40 node4_67

private theorem node4_22 : Ready 512 4374 1240 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node4_49 : Ready 512 4374 2698 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .O, .O, .H, .H, .O,
      .E, .E, .I, .D, .D, .O, .H, .H, .O]
    (by decide +kernel)

private theorem node5_76 : Ready 512 13122 4156 :=
  leaf
    [.H, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H]
    (by decide +kernel)

private theorem node6_157 : Ready 512 39366 8530 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O,
      .O, .H, .O, .H, .H, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O]
    (by decide +kernel)

private theorem node6_400 : Ready 512 39366 21652 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .H, .O, .O,
      .H, .H, .O, .O]
    (by decide +kernel)

private theorem node6_643 : Ready 512 39366 34774 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O,
      .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .O, .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I,
      .I, .E, .E, .I, .I, .E, .I, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .H, .H, .O, .O,
      .O, .O, .H, .H, .H, .O, .E, .E, .I, .I, .D, .D, .O, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O,
      .H, .H, .H, .O, .O, .O]
    (by decide +kernel)

private theorem node5_157 : Ready 512 13122 8530 :=
  split node6_157 node6_400 node6_643

private theorem node5_238 : Ready 512 13122 12904 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O,
      .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I,
      .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .O, .O, .H, .O, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .O,
      .E, .E, .I, .E, .I, .E, .I, .E, .E, .I, .I, .I, .D, .D, .D, .O, .H, .H, .H, .H, .H, .H, .H, .O, .O,
      .H, .H]
    (by decide +kernel)

private theorem node4_76 : Ready 512 4374 4156 :=
  split node5_76 node5_157 node5_238

private theorem node3_22 : Ready 512 1458 1240 :=
  split node4_22 node4_49 node4_76

private theorem node2_4 : Ready 512 486 268 :=
  split node3_4 node3_13 node3_22

private theorem node2_7 : Ready 512 486 430 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H,
      .O]
    (by decide +kernel)

private theorem node1_1 : Ready 512 162 106 :=
  split node2_1 node2_4 node2_7

private theorem node5_2 : Ready 512 13122 160 :=
  leaf
    [.H, .I, .I, .I, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .O, .O]
    (by decide +kernel)

private theorem node6_83 : Ready 512 39366 4534 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E,
      .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .O, .H,
      .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node6_326 : Ready 512 39366 17656 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O,
      .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H, .H, .O, .O, .H, .H, .O, .O, .O]
    (by decide +kernel)

private theorem node6_569 : Ready 512 39366 30778 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .H,
      .O, .O, .O, .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node5_83 : Ready 512 13122 4534 :=
  split node6_83 node6_326 node6_569

private theorem node5_164 : Ready 512 13122 8908 :=
  leaf
    [.H, .I, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O,
      .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .I, .I, .I, .E, .I, .E, .I, .D, .O,
      .O, .H, .O, .H, .H, .H, .H, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .I,
      .I]
    (by decide +kernel)

private theorem node4_2 : Ready 512 4374 160 :=
  split node5_2 node5_83 node5_164

private theorem node4_29 : Ready 512 4374 1618 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I,
      .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node4_56 : Ready 512 4374 3076 :=
  leaf
    [.H, .I, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O,
      .H, .O, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem node3_2 : Ready 512 1458 160 :=
  split node4_2 node4_29 node4_56

private theorem node3_11 : Ready 512 1458 646 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .D,
      .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node5_20 : Ready 512 13122 1132 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O, .O, .H, .H, .O, .E, .E,
      .I, .D, .D, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node5_101 : Ready 512 13122 5506 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O,
      .H, .H, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node5_182 : Ready 512 13122 9880 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E,
      .I, .E, .E, .E, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O, .O, .H, .H, .H, .O, .E, .E, .I, .I, .D,
      .O, .H, .O, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node4_20 : Ready 512 4374 1132 :=
  split node5_20 node5_101 node5_182

private theorem node4_47 : Ready 512 4374 2590 :=
  leaf
    [.H, .I, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O,
      .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O, .H, .O, .H, .H, .I, .D, .D, .O, .E, .E, .I, .E, .E,
      .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H,
      .H, .H, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem node5_74 : Ready 512 13122 4048 :=
  leaf
    [.H, .I, .I, .I, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I,
      .D, .O, .H, .O, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem node5_155 : Ready 512 13122 8422 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .O, .O]
    (by decide +kernel)

private theorem node6_236 : Ready 512 39366 12796 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I,
      .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E,
      .E, .I, .I, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .H, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D,
      .D, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node6_479 : Ready 512 39366 25918 :=
  leaf
    [.H, .I, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H]
    (by decide +kernel)

private theorem node6_722 : Ready 512 39366 39040 :=
  leaf
    [.H, .I, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .E, .E, .I, .D,
      .O, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .H, .O, .O, .H, .O, .H, .O, .E, .E,
      .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem node5_236 : Ready 512 13122 12796 :=
  split node6_236 node6_479 node6_722

private theorem node4_74 : Ready 512 4374 4048 :=
  split node5_74 node5_155 node5_236

private theorem node3_20 : Ready 512 1458 1132 :=
  split node4_20 node4_47 node4_74

private theorem node2_2 : Ready 512 486 160 :=
  split node3_2 node3_11 node3_20

private theorem node3_5 : Ready 512 1458 322 :=
  leaf
    [.H, .I, .I, .I, .I, .E, .I, .I]
    (by decide +kernel)

private theorem node5_14 : Ready 512 13122 808 :=
  leaf
    [.H, .I, .I, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H,
      .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O, .H, .H, .I, .D, .O, .H, .H, .H, .O, .O, .E, .E,
      .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .E, .I, .D, .D, .D, .O, .O, .H, .H, .H, .O, .O, .H, .O, .H,
      .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .E,
      .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .O, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .I,
      .I]
    (by decide +kernel)

private theorem node5_95 : Ready 512 13122 5182 :=
  leaf
    [.H, .I, .I, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H]
    (by decide +kernel)

private theorem node5_176 : Ready 512 13122 9556 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .E,
      .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .E, .E, .I,
      .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I,
      .E, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H,
      .H, .H, .H, .H, .H, .O, .O, .O]
    (by decide +kernel)

private theorem node4_14 : Ready 512 4374 808 :=
  split node5_14 node5_95 node5_176

private theorem node5_41 : Ready 512 13122 2266 :=
  leaf
    [.H, .I, .I, .I, .I, .E, .I, .D]
    (by decide +kernel)

private theorem node5_122 : Ready 512 13122 6640 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .O, .E, .E,
      .E, .E, .I, .E, .E, .E, .I, .I, .D, .D, .D, .O, .H, .O, .O, .H, .O, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node5_203 : Ready 512 13122 11014 :=
  leaf
    [.H, .I, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .H, .O,
      .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .O, .H, .O,
      .O, .H, .H, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem node4_41 : Ready 512 4374 2266 :=
  split node5_41 node5_122 node5_203

private theorem node5_68 : Ready 512 13122 3724 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .O,
      .H, .O, .H, .O, .H, .H, .H, .H, .I, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O, .E,
      .E, .I, .D, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_149 : Ready 512 39366 8098 :=
  leaf
    [.H, .I, .I, .I, .E, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .I, .I]
    (by decide +kernel)

private theorem node6_392 : Ready 512 39366 21220 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O,
      .H, .O, .O, .O, .H, .H, .O, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O,
      .H, .H, .H, .O, .O, .H, .O, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node6_635 : Ready 512 39366 34342 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .D, .D, .D, .O, .H, .H, .O, .O, .O, .O, .H,
      .O, .O, .E, .E, .I, .D, .D, .D, .D, .D]
    (by decide +kernel)

private theorem node5_149 : Ready 512 13122 8098 :=
  split node6_149 node6_392 node6_635

private theorem node5_230 : Ready 512 13122 12472 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .E, .E, .I, .D,
      .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .H, .H,
      .O, .E, .E, .I, .D, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node4_68 : Ready 512 4374 3724 :=
  split node5_68 node5_149 node5_230

private theorem node3_14 : Ready 512 1458 808 :=
  split node4_14 node4_41 node4_68

private theorem node5_23 : Ready 512 13122 1294 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E,
      .I, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .O, .H, .H, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node5_104 : Ready 512 13122 5668 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I,
      .I, .D, .O, .H, .O, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H,
      .O, .O]
    (by decide +kernel)

private theorem node5_185 : Ready 512 13122 10042 :=
  leaf
    [.H, .I, .I, .I, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem node4_23 : Ready 512 4374 1294 :=
  split node5_23 node5_104 node5_185

private theorem node5_50 : Ready 512 13122 2752 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E,
      .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O,
      .O, .H, .O, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem node5_131 : Ready 512 13122 7126 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .I, .E, .I, .D, .D, .D, .O, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node6_212 : Ready 512 39366 11500 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .O, .O, .O, .O, .E, .E, .E, .E, .E, .E,
      .I, .E, .E, .I, .I, .E, .I, .I, .D, .D, .D, .D, .O, .O, .H, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem node6_455 : Ready 512 39366 24622 :=
  leaf
    [.H, .I, .I, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H,
      .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D,
      .O, .E, .E, .I, .E, .E, .E, .I, .I, .I, .D, .D, .D, .O, .H, .H, .H, .H, .O, .O, .H, .O, .H, .H, .O,
      .O, .O]
    (by decide +kernel)

private theorem node6_698 : Ready 512 39366 37744 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I,
      .E, .E, .E, .E, .E, .E, .I, .D, .D, .D, .D, .O, .H, .H, .H, .O, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem node5_212 : Ready 512 13122 11500 :=
  split node6_212 node6_455 node6_698

private theorem node4_50 : Ready 512 4374 2752 :=
  split node5_50 node5_131 node5_212

private theorem node4_77 : Ready 512 4374 4210 :=
  leaf
    [.H, .I, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I,
      .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .H, .O, .O]
    (by decide +kernel)

private theorem node3_23 : Ready 512 1458 1294 :=
  split node4_23 node4_50 node4_77

private theorem node2_5 : Ready 512 486 322 :=
  split node3_5 node3_14 node3_23

private theorem node2_8 : Ready 512 486 484 :=
  leaf
    [.H, .I, .I, .I, .I, .I]
    (by decide +kernel)

private theorem node1_2 : Ready 512 162 160 :=
  split node2_2 node2_5 node2_8

theorem all : Ready 512 54 52 :=
  split node1_0 node1_1 node1_2

#print axioms all
end Row9_52

namespace Row11_19

private theorem node2_0 : Ready 2048 972 19 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node3_3 : Ready 2048 2916 343 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I,
      .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H,
      .O, .O, .H, .H]
    (by decide +kernel)

private theorem node3_12 : Ready 2048 2916 1315 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O,
      .O, .H, .O, .H, .O, .H, .O, .O, .O, .H, .H, .I, .E, .I, .I, .D, .O, .E, .E, .I, .E, .I, .E, .I, .D,
      .D, .O, .H, .O, .O, .H, .O, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .E, .I, .E, .I, .E,
      .I, .I, .I, .D, .D, .D, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node4_21 : Ready 2048 8748 2287 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H,
      .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .H,
      .O, .O, .O, .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H, .I, .I, .E, .E, .E, .E, .E, .I, .E, .E,
      .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .O, .H, .O, .O, .O, .H, .O, .H, .O, .E,
      .E, .I, .I, .D, .O, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .O, .H, .O,
      .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .O, .O, .H,
      .O, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O,
      .H, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .D, .O, .E, .E, .I, .E, .I, .E, .I, .E, .I, .I, .I,
      .D, .O, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .H, .H, .O, .E, .E, .I, .D,
      .D, .O, .H, .H, .O, .O, .H, .H]
    (by decide +kernel)

private theorem node4_48 : Ready 2048 8748 5203 :=
  leaf
    [.E, .E, .E, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O, .O, .H, .H]
    (by decide +kernel)

private theorem node4_75 : Ready 2048 8748 8119 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .H, .O,
      .H, .O]
    (by decide +kernel)

private theorem node3_21 : Ready 2048 2916 2287 :=
  split node4_21 node4_48 node4_75

private theorem node2_3 : Ready 2048 972 343 :=
  split node3_3 node3_12 node3_21

private theorem node3_6 : Ready 2048 2916 667 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O,
      .H, .H, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node3_15 : Ready 2048 2916 1639 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .I, .D,
      .D, .O, .O, .H, .O, .H, .H, .O, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .D, .D, .O, .H, .O,
      .E, .E, .I, .I, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .H, .O, .O, .O, .H, .O,
      .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H,
      .O, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node4_24 : Ready 2048 8748 2611 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .O, .E,
      .E, .I, .D, .D, .O, .H, .H, .O, .O, .O, .H, .H]
    (by decide +kernel)

private theorem node4_51 : Ready 2048 8748 5527 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .E, .E, .I,
      .D, .O, .E, .E, .I, .E, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .O, .H, .O, .E, .E, .I, .I,
      .D, .O, .H, .O, .H, .H, .H, .H, .O, .O, .H, .H]
    (by decide +kernel)

private theorem node4_78 : Ready 2048 8748 8443 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .H, .O, .H,
      .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .E, .E, .I, .D, .O,
      .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H,
      .H, .H, .O, .H, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem node3_24 : Ready 2048 2916 2611 :=
  split node4_24 node4_51 node4_78

private theorem node2_6 : Ready 2048 972 667 :=
  split node3_6 node3_15 node3_24

private theorem node1_0 : Ready 2048 324 19 :=
  split node2_0 node2_3 node2_6

private theorem node2_1 : Ready 2048 972 127 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .O,
      .H, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .O, .E, .E, .I,
      .D, .D, .O, .H, .H, .H, .O, .H, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .E, .I,
      .D, .O, .O, .H, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem node4_4 : Ready 2048 8748 451 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I,
      .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .H, .H, .O, .E, .E, .I, .D, .D, .O, .H, .H,
      .H, .O, .O, .O, .H, .H]
    (by decide +kernel)

private theorem node4_31 : Ready 2048 8748 3367 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .D, .D, .O, .H, .O, .O, .H, .H, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node4_58 : Ready 2048 8748 6283 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O,
      .E, .E, .E, .E, .I, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .H, .O, .O, .O, .O, .H, .O, .H, .O, .E,
      .E, .I, .I, .D, .D, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O,
      .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem node3_4 : Ready 2048 2916 451 :=
  split node4_4 node4_31 node4_58

private theorem node4_13 : Ready 2048 8748 1423 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H,
      .O, .H, .H, .O, .H, .O, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .E, .E, .I,
      .D, .D, .O, .H, .H, .O, .H, .H, .O, .H, .H, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node4_40 : Ready 2048 8748 4339 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .H, .O, .H, .H, .O,
      .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .H, .H, .I, .E,
      .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .H, .H, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node4_67 : Ready 2048 8748 7255 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .O,
      .H, .O, .H, .O, .H, .H, .H, .H, .I, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O, .O,
      .H, .H]
    (by decide +kernel)

private theorem node3_13 : Ready 2048 2916 1423 :=
  split node4_13 node4_40 node4_67

private theorem node3_22 : Ready 2048 2916 2395 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node2_4 : Ready 2048 972 451 :=
  split node3_4 node3_13 node3_22

private theorem node2_7 : Ready 2048 972 775 :=
  leaf
    [.E, .I, .E, .I, .D, .O, .O, .H, .O]
    (by decide +kernel)

private theorem node1_1 : Ready 2048 324 127 :=
  split node2_1 node2_4 node2_7

private theorem node3_2 : Ready 2048 2916 235 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node3_11 : Ready 2048 2916 1207 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H,
      .H, .H, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .O, .O, .E,
      .E, .I, .D, .D, .O, .H, .H, .H, .O, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .I, .I, .D,
      .O, .H, .O, .O, .O, .H, .H, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O,
      .H, .H, .O, .H, .O, .H, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem node3_20 : Ready 2048 2916 2179 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I,
      .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node2_2 : Ready 2048 972 235 :=
  split node3_2 node3_11 node3_20

private theorem node2_5 : Ready 2048 972 559 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .O, .E, .E, .I, .D,
      .D, .O, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node2_8 : Ready 2048 972 883 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .D,
      .O, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node1_2 : Ready 2048 324 235 :=
  split node2_2 node2_5 node2_8

theorem all : Ready 2048 108 19 :=
  split node1_0 node1_1 node1_2

#print axioms all
end Row11_19

namespace Row11_73

private theorem node2_0 : Ready 2048 972 73 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .O, .E, .E, .I, .D,
      .D, .O, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node2_3 : Ready 2048 972 397 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .D,
      .O, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node3_6 : Ready 2048 2916 721 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I,
      .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node3_15 : Ready 2048 2916 1693 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node5_24 : Ready 2048 26244 2665 :=
  leaf
    [.E, .E, .E, .I, .I, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .O, .O,
      .O, .O, .O, .H, .H, .H, .H, .H, .O, .E, .E, .I, .I, .E, .I, .D, .D, .D, .O, .O, .H, .O, .O, .E, .E,
      .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .H, .H, .H, .I, .E, .I, .E,
      .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O,
      .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .I, .I, .I]
    (by decide +kernel)

private theorem node5_105 : Ready 2048 26244 11413 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .O, .H, .O, .O, .E, .E,
      .I, .D, .D, .D, .D, .D]
    (by decide +kernel)

private theorem node5_186 : Ready 2048 26244 20161 :=
  leaf
    [.E, .I, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H,
      .H, .O, .O, .H, .H, .H, .H, .O, .O, .O, .H, .H, .I, .E, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H,
      .O, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I,
      .E, .I, .D, .D, .D, .D, .O, .H, .O, .H, .H, .H, .H, .O, .O, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node4_24 : Ready 2048 8748 2665 :=
  split node5_24 node5_105 node5_186

private theorem node4_51 : Ready 2048 8748 5581 :=
  leaf
    [.E, .I, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node4_78 : Ready 2048 8748 8497 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .O, .O, .H,
      .O, .O, .E, .E, .I, .D, .D, .D, .D, .D, .D, .O, .H]
    (by decide +kernel)

private theorem node3_24 : Ready 2048 2916 2665 :=
  split node4_24 node4_51 node4_78

private theorem node2_6 : Ready 2048 972 721 :=
  split node3_6 node3_15 node3_24

private theorem node1_0 : Ready 2048 324 73 :=
  split node2_0 node2_3 node2_6

private theorem node3_1 : Ready 2048 2916 181 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E,
      .E, .E, .I, .D, .D, .D, .D, .O, .H, .H, .H, .O, .O, .H, .O, .O, .O, .H, .O, .E, .E, .I, .E, .E, .E,
      .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .H,
      .O]
    (by decide +kernel)

private theorem node4_10 : Ready 2048 8748 1153 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .I, .D,
      .O, .H, .O, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E,
      .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .H, .H, .H, .H, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node4_37 : Ready 2048 8748 4069 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E,
      .E, .E, .I, .D, .D, .D, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H,
      .O, .H, .H, .H, .H, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .O, .O, .H, .H]
    (by decide +kernel)

private theorem node4_64 : Ready 2048 8748 6985 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .H, .O, .E,
      .E, .I, .D, .D, .O, .H, .H, .O, .O, .O, .H, .H]
    (by decide +kernel)

private theorem node3_10 : Ready 2048 2916 1153 :=
  split node4_10 node4_37 node4_64

private theorem node3_19 : Ready 2048 2916 2125 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O,
      .H, .H, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node2_1 : Ready 2048 972 181 :=
  split node3_1 node3_10 node3_19

private theorem node2_4 : Ready 2048 972 505 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node4_7 : Ready 2048 8748 829 :=
  leaf
    [.E, .E, .E, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O, .O, .H, .H]
    (by decide +kernel)

private theorem node4_34 : Ready 2048 8748 3745 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .H, .O,
      .H, .O]
    (by decide +kernel)

private theorem node5_61 : Ready 2048 26244 6661 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O,
      .O, .E, .E, .I, .D, .D, .O, .H, .H, .H, .H, .O, .O, .O, .H, .H]
    (by decide +kernel)

private theorem node5_142 : Ready 2048 26244 15409 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .I, .D, .O,
      .H, .H, .H, .O, .O, .O, .H, .H, .H, .H, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node5_223 : Ready 2048 26244 24157 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .O, .O, .H, .H]
    (by decide +kernel)

private theorem node4_61 : Ready 2048 8748 6661 :=
  split node5_61 node5_142 node5_223

private theorem node3_7 : Ready 2048 2916 829 :=
  split node4_7 node4_34 node4_61

private theorem node5_16 : Ready 2048 26244 1801 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I, .D, .D, .O, .H, .O, .H, .H, .O, .H, .H,
      .O, .O, .O, .H, .H]
    (by decide +kernel)

private theorem node5_97 : Ready 2048 26244 10549 :=
  leaf
    [.E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H,
      .H, .O, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H,
      .O, .H, .H, .O, .H, .O, .H, .H, .O, .H, .H, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I,
      .E, .I, .I, .D, .D, .O, .O, .H, .H, .H, .H, .O, .H, .H, .H, .H, .O, .O, .H, .O]
    (by decide +kernel)

private theorem node5_178 : Ready 2048 26244 19297 :=
  leaf
    [.E, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .O, .E,
      .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .H, .H, .O, .H, .H, .I, .E, .I, .E, .E, .E, .I, .E,
      .E, .E, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .H, .H, .I, .E, .I, .D, .O,
      .O, .H, .H, .H, .H, .O, .O, .H, .O]
    (by decide +kernel)

private theorem node4_16 : Ready 2048 8748 1801 :=
  split node5_16 node5_97 node5_178

private theorem node4_43 : Ready 2048 8748 4717 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O,
      .H, .H, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node4_70 : Ready 2048 8748 7633 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .O, .H, .H, .I,
      .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .O, .H, .H]
    (by decide +kernel)

private theorem node3_16 : Ready 2048 2916 1801 :=
  split node4_16 node4_43 node4_70

private theorem node3_25 : Ready 2048 2916 2773 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O,
      .O, .H, .O, .H, .O, .H, .O, .O, .O, .H, .H, .I, .E, .I, .I, .D, .O, .E, .E, .I, .E, .I, .E, .I, .D,
      .D, .O, .H, .O, .O, .H, .O, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .E, .I, .E, .I, .E,
      .I, .I, .I, .D, .D, .D, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node2_7 : Ready 2048 972 829 :=
  split node3_7 node3_16 node3_25

private theorem node1_1 : Ready 2048 324 181 :=
  split node2_1 node2_4 node2_7

private theorem node2_2 : Ready 2048 972 289 :=
  leaf
    [.E, .I, .E, .I, .D, .O, .O, .H, .O]
    (by decide +kernel)

private theorem node3_5 : Ready 2048 2916 613 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I,
      .I, .D, .O, .H, .O, .H, .H, .O, .O, .H, .O, .O, .E, .E, .I, .D, .D, .O, .H, .H, .O, .H, .O, .E, .E,
      .I, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .D, .D, .D, .O, .H, .H, .H, .O, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node3_14 : Ready 2048 2916 1585 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .E, .E, .I, .D, .O, .E, .E, .E, .E, .I,
      .I, .D, .D, .O, .O, .H, .O, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node3_23 : Ready 2048 2916 2557 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .I, .D, .D, .O, .H, .O, .O, .O, .H, .H]
    (by decide +kernel)

private theorem node2_5 : Ready 2048 972 613 :=
  split node3_5 node3_14 node3_23

private theorem node3_8 : Ready 2048 2916 937 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node4_17 : Ready 2048 8748 1909 :=
  leaf
    [.E, .E, .E, .I, .I, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .H, .H, .O, .O, .O,
      .H, .O, .E, .E, .I, .I, .I, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H,
      .H, .H, .O, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node4_44 : Ready 2048 8748 4825 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .O, .O, .H, .O, .H, .H,
      .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .I, .I, .I, .D, .D, .D, .O, .H, .H, .H, .H, .O, .H,
      .O, .O, .O, .H, .H]
    (by decide +kernel)

private theorem node4_71 : Ready 2048 8748 7741 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .D, .D, .O, .H, .O, .O, .H, .H, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node3_17 : Ready 2048 2916 1909 :=
  split node4_17 node4_44 node4_71

private theorem node4_26 : Ready 2048 8748 2881 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .O,
      .H, .O, .H, .O, .H, .H, .H, .H, .I, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O, .O,
      .H, .H]
    (by decide +kernel)

private theorem node4_53 : Ready 2048 8748 5797 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H,
      .O, .H, .H, .O, .H, .O, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .E, .E, .I,
      .D, .D, .O, .H, .H, .O, .H, .H, .O, .H, .H, .H, .H, .O, .H, .O]
    (by decide +kernel)

private theorem node4_80 : Ready 2048 8748 8713 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .D, .O, .O, .H, .O, .H, .H, .O,
      .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .O, .H, .H,
      .O, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .D, .O, .H, .H, .H, .O, .O, .H,
      .O, .H, .H, .H, .H, .H, .O]
    (by decide +kernel)

private theorem node3_26 : Ready 2048 2916 2881 :=
  split node4_26 node4_53 node4_80

private theorem node2_8 : Ready 2048 972 937 :=
  split node3_8 node3_17 node3_26

private theorem node1_2 : Ready 2048 324 289 :=
  split node2_2 node2_5 node2_8

theorem all : Ready 2048 108 73 :=
  split node1_0 node1_1 node1_2

#print axioms all
end Row11_73

namespace Row11_46

theorem all : Ready 2048 54 46 :=
  leaf
    [.H, .I]
    (by decide +kernel)

#print axioms all
end Row11_46

namespace Row10_12

theorem all : Ready 1024 216 12 :=
  leaf
    [.H, .H, .O, .E, .E, .I]
    (by decide +kernel)

#print axioms all
end Row10_12

end CollatzConjecture.PowerShiftData
