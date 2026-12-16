import Collatz.Community.Ledger.Row314CommonSignTrie

namespace CollatzConjecture.Row314IndexedSignTrie
open Row314CommonSignTrie
open Row314OriginalTernaryCover (Applies)

/-- Addresses refer directly to original table records by index. -/
inductive IndexTree where
  | leaf (ids : List Nat)
  | split (ids : List Nat) (zero one two : IndexTree)

def IndexTree.realize (lookup : Nat → Option Ticket) : IndexTree → Trie
  | .leaf ids => .leaf (ids.filterMap lookup)
  | .split ids z o t => .split (ids.filterMap lookup)
      (z.realize lookup) (o.realize lookup) (t.realize lookup)

theorem IndexTree.lookup_of_mem (lookup : Nat → Option Ticket) (t : IndexTree)
    {g : Ticket} (h : (t.realize lookup).Contains g) : ∃ i, lookup i = some g := by
  induction t with
  | leaf ids =>
    obtain ⟨i,_,found⟩ := List.mem_filterMap.mp h
    exact ⟨i,found⟩
  | split ids z o t hz ho ht =>
    change g ∈ ids.filterMap lookup ∨ (z.realize lookup).Contains g ∨
      (o.realize lookup).Contains g ∨ (t.realize lookup).Contains g at h
    rcases h with localHit | left | middle | right
    · obtain ⟨i,_,found⟩ := List.mem_filterMap.mp localHit
      exact ⟨i,found⟩
    · exact hz left
    · exact ho middle
    · exact ht right

theorem IndexTree.select (lookup : Nat → Option Ticket) (t : IndexTree) {b d i : Nat}
    (complete : ((t.realize lookup).score b d).testBit i = true) (n : Nat) :
    ∃ j g, lookup j = some g ∧ Applies g.grant i (b+d*n) := by
  obtain ⟨g,inside,domain⟩ := (t.realize lookup).sound complete n
  obtain ⟨j,found⟩ := t.lookup_of_mem lookup inside
  exact ⟨j,g,found,domain⟩

#print axioms IndexTree.select
end CollatzConjecture.Row314IndexedSignTrie
