import Collatz.Community.Ledger.WalletPoleShortPage00
import Collatz.Community.Ledger.WalletPoleShortPage01
import Collatz.Community.Ledger.WalletPoleShortPage02
import Collatz.Community.Ledger.WalletPoleShortPage03
import Collatz.Community.Ledger.WalletPoleShortPage04
import Collatz.Community.Ledger.WalletPoleShortPage05
import Collatz.Community.Ledger.WalletPoleShortPage06
import Collatz.Community.Ledger.WalletPoleShortPage07
namespace CollatzConjecture.WalletPoleShortBook
open WalletPoleShortReceipts (Entry test)
def rows : List Entry := WalletPoleShortPage00.rows ++ WalletPoleShortPage01.rows ++ WalletPoleShortPage02.rows ++ WalletPoleShortPage03.rows ++ WalletPoleShortPage04.rows ++ WalletPoleShortPage05.rows ++ WalletPoleShortPage06.rows ++ WalletPoleShortPage07.rows
theorem checked : rows.all test=true := by
  simp only [rows,List.all_append,WalletPoleShortPage00.checked,WalletPoleShortPage01.checked,WalletPoleShortPage02.checked,WalletPoleShortPage03.checked,WalletPoleShortPage04.checked,WalletPoleShortPage05.checked,WalletPoleShortPage06.checked,WalletPoleShortPage07.checked, Bool.and_self]
set_option maxRecDepth 50000
theorem size : rows.length=1191 := by
  simp only [rows,List.length_append]
  rfl
#print axioms checked
#print axioms size
end CollatzConjecture.WalletPoleShortBook
