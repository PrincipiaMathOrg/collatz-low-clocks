import Collatz.Community.Ledger.TriplingFiveRowRankReduction

/-!
# Five-row rank: the witness leaf where (288,244) and (288,82) collide

Kernel-checked record of the leaf reported by @erichou (findings n-1e893da84d) for the part
"Five-row rank" (m-48b888c1c386). Cell `14875 + 62208 k` (here `62208 = 2^8 * 3^5`, and
`14875 ≡ 187 mod 288`), cover test `gPlain` with the 38 purse (`F = den = 38`).

* `base` = DDDIDDGOOHHOHHOOHHIDROOHODDIRH is accepted at M9 and rejected at
  `marks5 = M9 ++ [(288,244),(288,28),(288,82),(576,460)]`; its G gate is bought at the form
  `(317332, 1327104)`, entirely in `244 mod 288`.
* `alt` = ODDIIDIDGOHOHOHHOHHOHODDIRH is accepted at Six = M9 ++ [(288,244),(288,28),(576,460)]
  and rejected at `marks5`; its G gate `(105778, 442368)` lies entirely in `82 mod 288`.

So on this cell the two short routes buy one gate each, one in each of the classes 244 and 82
mod 288, and charging both kills both. This proves only these two words fail; that no other
word or fork closes the cell is the computed (not proved) part of n-1e893da84d.
-/

namespace CollatzConjecture.TriplingFiveRowWitness
open TriplingChargedClassRank TriplingAffineRoute

def M9 : List (ℕ × ℕ) := TriplingClockTwoNine.marks
def six : List (ℕ × ℕ) := TriplingClockTwoNine.marks ++ [(288,244),(288,28),(576,460)]
def marks5 : List (ℕ × ℕ) := TriplingFiveRowRank.marks

theorem marks5_eq : marks5 = TriplingClockTwoNine.marks ++ [(288,244),(288,28),(288,82),(576,460)] :=
  rfl

def base : List ℕ := TriplingTowerForkRoute.digits "DDDIDDGOOHHOHHOOHHIDROOHODDIRH"
def alt : List ℕ := TriplingTowerForkRoute.digits "ODDIIDIDGOHOHOHHOHHOHODDIRH"

theorem base_accepted_M9 : gPlain M9 14875 62208 38 38 base = true := by decide +kernel
theorem base_rejected_marks5 : gPlain marks5 14875 62208 38 38 base = false := by decide +kernel
theorem alt_accepted_six : gPlain six 14875 62208 38 38 alt = true := by decide +kernel
theorem alt_rejected_marks5 : gPlain marks5 14875 62208 38 38 alt = false := by decide +kernel

/-- The two gate forms and their classes. -/
theorem gate_classes : 317332 % 288 = 244 ∧ 1327104 % 288 = 0 ∧
    105778 % 288 = 82 ∧ 442368 % 288 = 0 := by decide

theorem base_gate_not_permitted : permit marks5 (317332, 1327104) = false := by decide +kernel
theorem base_gate_permitted_M9 : permit M9 (317332, 1327104) = true := by decide +kernel
theorem alt_gate_not_permitted : permit marks5 (105778, 442368) = false := by decide +kernel
theorem alt_gate_permitted_six : permit six (105778, 442368) = true := by decide +kernel

/-- The word leaves `.word base` and `.word alt` both fail the five-row cover test at `marks5`
on the cell `14875 + 62208 k`. -/
theorem leaves_fail :
    gSafe marks5 38 38 (.word base) 14875 62208 = false ∧
    gSafe marks5 38 38 (.word alt) 14875 62208 = false :=
  by decide +kernel

end CollatzConjecture.TriplingFiveRowWitness
