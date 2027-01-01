import Collatz.Community.Ledger.Row314LongFloorKPart0
import Collatz.Community.Ledger.Row314LongFloorKPart1
import Collatz.Community.Ledger.Row314LongFloorKPart2
import Collatz.Community.Ledger.Row314LongFloorKPart3
import Collatz.Community.Ledger.Row314LongFloorKPart4
import Collatz.Community.Ledger.Row314LongFloorKPart5

namespace CollatzConjecture.Row314LongFloorK
def cells : List ℕ := Part0.cells ++ Part1.cells ++ Part2.cells ++ Part3.cells ++ Part4.cells ++ Part5.cells

theorem count : cells.length = 41 := by decide +kernel

theorem selected_original {v : ℕ} (selected : v ∈ cells) : Paid v := by
  simp only [cells,List.mem_append] at selected
  rcases selected with ((((h | h) | h) | h) | h) | h
  · exact Part0.funded v h
  · exact Part1.funded v h
  · exact Part2.funded v h
  · exact Part3.funded v h
  · exact Part4.funded v h
  · exact Part5.funded v h

#print axioms count
#print axioms selected_original
end CollatzConjecture.Row314LongFloorK
