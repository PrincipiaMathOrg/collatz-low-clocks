import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart00
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart01
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart02
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart03
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart04
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart05
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart06
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart07
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart08
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart09
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart10
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart11
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart12
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart13
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart14
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart15
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart16
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart17
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart18
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart19
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart20
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart21
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart22
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart23
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart24
import Collatz.Community.Ledger.Row314GlobalQRay3GraphPart25
import Collatz.Community.Ledger.Axis36ShortReturn

namespace CollatzConjecture.Row314GlobalQRay3Graph

open Row314GraphModularAvoid
open Row314CompFiveData (header)
open Row314CheckedSegments (append)
set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
set_option exponentiation.threshold 2048

theorem book_checks : Checks Row314CompFiveGraph.book target emptyRows := by
  exact (append_checks (append_checks (append_checks (append_checks part0 (append_checks part1 part2)) (append_checks part3 (append_checks part4 part5))) (append_checks (append_checks part6 (append_checks part7 part8)) (append_checks (append_checks part9 part10) (append_checks part11 part12)))) (append_checks (append_checks (append_checks part13 (append_checks part14 part15)) (append_checks part16 (append_checks part17 part18))) (append_checks (append_checks part19 (append_checks part20 part21)) (append_checks (append_checks part22 part23) (append_checks part24 part25)))))

theorem no_used {i u c : ℕ} (used : Row314CompFiveGraph.Used i u c) : ¬ In target c := by
  apply safe (bad := emptyRows) (fun i n hi => by simpa only [Nat.zero_add] using (book_checks i n hi)) used
  intro r hr
  simp [emptyRows] at hr

theorem no_terminal_of_mod {b : ℕ} (hb : b % 2654208 = 656722) (h : ℕ) :
    ¬ Row314CostedPointed.terminal h b := by
  rintro ⟨z, _, used, _⟩
  exact no_used used (show In target b from hb)

theorem unmarked_of_mod {b : ℕ} (hb : b % 2654208 = 656722) :
    Axis36ShortReturn.Unmarked b := by
  rintro ⟨_, h, _, _, _, term, _⟩
  exact no_terminal_of_mod hb h term

theorem unmarked (t : ℕ) :
    Axis36ShortReturn.Unmarked (2826513738369729874 + 3327916660110655488*t) := by
  apply unmarked_of_mod
  rw [show 2826513738369729874 + 3327916660110655488*t =
    656722 + 2654208 * (1064917948544 + 1253826625536*t) by ring]
  simp

#print axioms no_used
#print axioms no_terminal_of_mod
#print axioms unmarked_of_mod
#print axioms unmarked

end CollatzConjecture.Row314GlobalQRay3Graph
