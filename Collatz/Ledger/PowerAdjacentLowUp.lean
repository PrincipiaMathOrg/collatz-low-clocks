import Collatz.Ledger.PowerAdjacentWalk

/-!
# Adjacent payments on the low set in the up direction

Generated from exact paths by h1_adjacent_lean.py.
All numerical comparisons and path splits are kernel checked.
-/
namespace CollatzConjecture.PowerAdjacentWalk
set_option maxRecDepth 65000
set_option maxHeartbeats 24000000

abbrev lowUp : Scheme := ⟨.low, 1163, true, false⟩

namespace LowUp7

private theorem n9_0 : Solves lowUp 216 7 :=
  leaf [.U,.O,.O,.E,.A,.O,.E,.A,.E,.A,.E,.A,.E,.A,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n9_3 : Solves lowUp 216 79 :=
  leaf [.A,.H] (by decide +kernel)

private theorem n9_6 : Solves lowUp 216 151 :=
  leaf [.A,.H] (by decide +kernel)

private theorem n3_0 : Solves lowUp 72 7 :=
  split n9_0 n9_3 n9_6

private theorem n3_1 : Solves lowUp 72 31 :=
  leaf [.E,.I,.I] (by decide +kernel)

private theorem n9_2 : Solves lowUp 216 55 :=
  leaf [.E,.E,.E,.E,.A,.O,.H,.O,.H,.H,.H,.H,.I] (by decide +kernel)

private theorem n9_5 : Solves lowUp 216 127 :=
  leaf [.U,.O,.O,.E,.A,.I,.I,.A,.H,.H,.H] (by decide +kernel)

private theorem n9_8 : Solves lowUp 216 199 :=
  leaf [.U,.O,.O,.E,.A,.I,.I,.A,.H,.H,.H] (by decide +kernel)

private theorem n3_2 : Solves lowUp 72 55 :=
  split n9_2 n9_5 n9_8

theorem solved : Solves lowUp 24 7 :=
  split n3_0 n3_1 n3_2

#print axioms solved
end LowUp7

namespace LowUp15

private theorem n9_0 : Solves lowUp 216 15 :=
  leaf [.U,.O,.O,.O,.E,.A,.E,.A,.E,.A,.E,.A,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_3 : Solves lowUp 648 87 :=
  leaf [.U,.O,.O,.O,.E,.A,.E,.E,.E,.E,.I,.A,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_12 : Solves lowUp 648 303 :=
  leaf [.U,.E,.I,.I,.I,.I] (by decide +kernel)

private theorem n27_21 : Solves lowUp 648 519 :=
  leaf [.U,.O,.O,.O,.E,.A,.E,.E,.E,.E,.I,.A,.I,.I,.I,.A,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n9_3 : Solves lowUp 216 87 :=
  split n27_3 n27_12 n27_21

private theorem n9_6 : Solves lowUp 216 159 :=
  leaf [.U,.O,.O,.O,.E,.A,.E,.A,.E,.A,.E,.A,.I,.I,.I,.A,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n3_0 : Solves lowUp 72 15 :=
  split n9_0 n9_3 n9_6

private theorem n9_1 : Solves lowUp 216 39 :=
  leaf [.U,.A,.H,.H] (by decide +kernel)

private theorem n9_4 : Solves lowUp 216 111 :=
  leaf [.U,.O,.O,.O,.E,.A,.E,.A,.E,.A,.E,.A,.E,.A,.I,.E,.A,.I,.I,.A,.H,.H,.H,.H,.H,.H,.H,.H] (by decide +kernel)

private theorem n9_7 : Solves lowUp 216 183 :=
  leaf [.U,.A,.H,.H] (by decide +kernel)

private theorem n3_1 : Solves lowUp 72 39 :=
  split n9_1 n9_4 n9_7

private theorem n9_2 : Solves lowUp 216 63 :=
  leaf [.U,.O,.O,.O,.E,.A,.E,.A,.I,.I,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n27_5 : Solves lowUp 648 135 :=
  leaf [.U,.O,.E,.E,.E,.A,.I,.I,.A,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n27_14 : Solves lowUp 648 351 :=
  leaf [.U,.O,.E,.E,.E,.A,.I,.I,.A,.H,.H,.H,.O,.H,.H] (by decide +kernel)

private theorem n27_23 : Solves lowUp 648 567 :=
  leaf [.U,.O,.O,.O,.E,.A,.E,.E,.E,.E,.I,.A,.E,.A,.I,.I,.I,.A,.H,.H,.H,.H,.O,.H,.H,.H,.H] (by decide +kernel)

private theorem n9_5 : Solves lowUp 216 135 :=
  split n27_5 n27_14 n27_23

private theorem n9_8 : Solves lowUp 216 207 :=
  leaf [.U,.O,.O,.O,.E,.A,.E,.A,.I,.I,.I,.A,.H,.H,.H,.H] (by decide +kernel)

private theorem n3_2 : Solves lowUp 72 63 :=
  split n9_2 n9_5 n9_8

theorem solved : Solves lowUp 24 15 :=
  split n3_0 n3_1 n3_2

#print axioms solved
end LowUp15

namespace LowUp27

theorem solved : Solves lowUp 96 27 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.A,.O,.E,.A,.E,.A,.I,.I,.I,.A,.H,.H,.H,.H,.H] (by decide +kernel)

#print axioms solved
end LowUp27

namespace LowUp91

theorem solved : Solves lowUp 96 91 :=
  leaf [.O,.O,.H,.U,.O,.O,.E,.A,.O,.E,.A,.E,.A,.I,.I,.I,.A,.H,.H,.H,.H,.H] (by decide +kernel)

#print axioms solved
end LowUp91

end CollatzConjecture.PowerAdjacentWalk
