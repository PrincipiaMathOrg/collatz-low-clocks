import Collatz.Community.Ledger.Row314Exact30WalletPage
import Collatz.Community.Ledger.Row314Exact30TernaryTables

namespace CollatzConjecture.Row314Exact30IndexedWalletPage
open Row314Exact30WalletPage (Coupon Price check verified)
open Row314Exact30TernaryTables (Table)

/-- The covering trie indexes pure ternary tickets in native t coordinates. -/
def native (c : Coupon) : Bool := decide (c.entry.offset = 0 ∧ c.entry.binaryStride = 1)

theorem verified_at {prices : Array Price} (cs : List Coupon) (coordinates : cs.all native = true)
    (funded : cs.all (check prices) = true)
    (i : Nat) (e : Row314Common13TicketData.Entry)
    (result : cs[i]?.map Coupon.entry = some e) :
    e.offset = 0 ∧ e.binaryStride = 1 ∧ Row314Exact30SignedPortfolio.Verified e := by
  cases hit : cs[i]? with
  | none => simp [hit] at result
  | some c =>
    have same : c.entry = e := by simpa [hit] using result
    subst e
    have mem : c ∈ cs := List.mem_of_getElem? hit
    obtain ⟨offset,stride⟩ := of_decide_eq_true (List.all_eq_true.mp coordinates c mem)
    exact ⟨offset,stride,verified (List.all_eq_true.mp funded c mem)⟩

def table {prices : Array Price} (cs : List Coupon) (coordinates : cs.all native = true)
    (funded : cs.all (check prices) = true) : Table where
  read i := cs[i]?.map Coupon.entry
  authentic := verified_at (prices := prices) cs coordinates funded

#print axioms verified_at

#print axioms table
end CollatzConjecture.Row314Exact30IndexedWalletPage
