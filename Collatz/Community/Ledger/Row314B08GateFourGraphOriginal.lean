import Collatz.Community.Ledger.Row314B08GateFourGraphPart00
import Collatz.Community.Ledger.Row314B08GateFourGraphPart01
import Collatz.Community.Ledger.Row314B08GateFourGraphPart02
import Collatz.Community.Ledger.Row314B08GateFourGraphPart03
import Collatz.Community.Ledger.Row314B08GateFourGraphPart04
import Collatz.Community.Ledger.Row314B08GateFourGraphPart05
import Collatz.Community.Ledger.Row314B08GateFourGraphPart06
import Collatz.Community.Ledger.Row314B08GateFourGraphPart07
import Collatz.Community.Ledger.Row314B08GateFourGraphPart08
import Collatz.Community.Ledger.Row314B08GateFourGraphPart09
import Collatz.Community.Ledger.Row314B08GateFourGraphPart10
import Collatz.Community.Ledger.Row314B08GateFourGraphPart11
import Collatz.Community.Ledger.Row314B08GateFourGraphPart12
import Collatz.Community.Ledger.Row314B08GateFourGraphPart13
import Collatz.Community.Ledger.Row314B08GateFourGraphPart14
import Collatz.Community.Ledger.Row314B08GateFourGraphPart15
import Collatz.Community.Ledger.Row314B08GateFourGraphPart16
import Collatz.Community.Ledger.Row314B08GateFourGraphPart17
import Collatz.Community.Ledger.Row314B08GateFourGraphPart18
import Collatz.Community.Ledger.Row314B08GateFourGraphPart19
import Collatz.Community.Ledger.Row314B08GateFourGraphPart20
import Collatz.Community.Ledger.Row314B08GateFourGraphPart21
import Collatz.Community.Ledger.Row314B08GateFourGraphPart22
import Collatz.Community.Ledger.Row314B08GateFourGraphPart23
import Collatz.Community.Ledger.Row314B08GateFourGraphPart24
import Collatz.Community.Ledger.Row314B08GateFourGraphPart25
import Collatz.Community.Ledger.Axis36ShortReturn

namespace CollatzConjecture.Row314B08GateFourGraph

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

theorem no_terminal (w h : ℕ) : ¬ Row314CostedPointed.terminal h (Axis36OddGate.B w) := by
  rintro ⟨z, _, used, _⟩
  apply no_used used
  change (223732944658 + 130459631616*w) % 5435817984 = 864407314 % 5435817984
  rw [show 223732944658 + 130459631616*w = 864407314 + 5435817984*(41 + 24*w) by ring]
  simp

theorem unmarked (w : ℕ) : Axis36ShortReturn.Unmarked (Axis36OddGate.B w) := by
  rintro ⟨_, h, _, _, _, term, _⟩
  exact no_terminal w h term

theorem pay_nine {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {t : ℕ} (lane : Axis36ShortReturn.Lane t)
    (helpers : Axis36OddGate.Helpers P (Axis36ShortReturn.gate t))
    (below : Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P
      (Axis36OddGate.B (Axis36ShortReturn.gate t))) :
    Axis36OddGate.Agree P (Axis36OddGate.B (Axis36ShortReturn.gate t)) :=
  Axis36ShortReturn.pay_nine inv lane helpers (unmarked _) below

#print axioms no_used
#print axioms no_terminal
#print axioms unmarked
#print axioms pay_nine

end CollatzConjecture.Row314B08GateFourGraph
