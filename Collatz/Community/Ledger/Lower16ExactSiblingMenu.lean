import Collatz.Community.Ledger.Lower16PrimitiveBudget
import Collatz.Community.Ledger.Row314CompFiveGraph
namespace CollatzConjecture.Lower16ExactSiblingMenu
open Lower16PrimitiveBudget
set_option maxRecDepth 60000
set_option maxHeartbeats 60000000

theorem checked : inspect Row314CompFiveGraph.book.get Row314CompFiveData.header 16 1156 (56740,131072)=true :=by decide +kernel
theorem only {c z : ℕ} (terminal : Row314CompFiveGraph.Used 1156 (56740+131072*z) c) (lt : c<bind buyer z) :
    ∃ f∈siblings,c=bind f z :=by
  rcases sound z checked terminal rfl with big|small
  · omega
  · exact small
#print axioms only
end CollatzConjecture.Lower16ExactSiblingMenu
