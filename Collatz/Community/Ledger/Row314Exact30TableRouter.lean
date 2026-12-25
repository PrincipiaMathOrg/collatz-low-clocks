import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Exact30TernaryTables
import Collatz.Community.Ledger.Row314OrderedTernaryShape

namespace CollatzConjecture.Row314Exact30TableRouter
open Row314Common13TicketData (Entry)
open Row314Exact30TernaryTables (Table Covers)
open Row314Exact30SignedPortfolio (Verified)
open Row314OrderedTernaryShape (ShapeNode Layout decode checkedRoot)

def routedRead (pages : Array Table) (whereAt : Nat → Option (Nat × Nat))
    (id : Nat) : Option Entry := do
  let (page, row) ← whereAt id
  let t ← pages[page]?
  t.read row

/-- An invalid page or row has no entry. Each successful lookup carries the
    source-coordinate and original-price proofs from that exact row. -/
def route (pages : Array Table) (whereAt : Nat → Option (Nat × Nat)) : Table where
  read := routedRead pages whereAt
  authentic := by
    intro id e found
    cases addr : whereAt id with
    | none => simp [routedRead,addr] at found
    | some p =>
      rcases p with ⟨page,row⟩
      cases sub : pages[page]? with
      | none => simp [routedRead,addr,sub] at found
      | some t => exact t.authentic row e (by simpa [routedRead,addr,sub] using found)

/-- Source words and original prices can be checked on separate pages. The
    ternary address bound to the ticket is checked again at every leaf. -/
theorem purchased {nodes : List ShapeNode} {root sign offset base stride : Nat}
    {pages : Array Table} {whereAt : Nat → Option (Nat × Nat)}
    (ok : checkedRoot nodes root (route pages whereAt).lookup sign offset base stride = true) :
    Covers sign base stride := by
  cases decoded : decode nodes root with
  | none => simp [checkedRoot,decoded] at ok
  | some layout =>
    have checked : layout.shape.check (route pages whereAt).lookup sign offset base stride = true := by
      simpa [checkedRoot,decoded] using ok
    exact (route pages whereAt).sound (layout.shape.tree offset) sign base stride
      ((layout.shape.tree_check _ _ _ _ _).trans checked)

#print axioms route
#print axioms purchased
end CollatzConjecture.Row314Exact30TableRouter
