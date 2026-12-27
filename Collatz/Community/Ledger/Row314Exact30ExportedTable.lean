import Collatz.Community.Ledger.Row314Exact30IndexedWalletPage

namespace CollatzConjecture.Row314Exact30ExportedTable
open Row314Exact30WalletPage (Coupon)
open Row314Exact30IndexedWalletPage (native)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30TernaryTables (Table)

/-- Turn the public membership theorem of a funded page into an indexed table. -/
theorem exported_at (cs : List Coupon) (coordinates : cs.all native = true)
    (funded : ∀ {c : Coupon}, c ∈ cs → Verified c.entry)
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
    exact ⟨offset,stride,funded mem⟩

def ofPage (cs : List Coupon) (coordinates : cs.all native = true)
    (funded : ∀ {c : Coupon}, c ∈ cs → Verified c.entry) : Table where
  read i := cs[i]?.map Coupon.entry
  authentic := exported_at cs coordinates (@funded)

#print axioms exported_at

#print axioms ofPage
end CollatzConjecture.Row314Exact30ExportedTable
