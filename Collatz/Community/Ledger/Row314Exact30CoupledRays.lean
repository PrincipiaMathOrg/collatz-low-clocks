import Collatz.Community.Ledger.Row314Exact30WalletPage

namespace CollatzConjecture.Row314Exact30CoupledRays
open Row314Exact30WalletPage (Coupon)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30OriginalClient (source buyer)
open Row314Exact30InteriorBuyer (markedIndex at_buyer)
open Row314RunOneSourceOriginalClient (Witness)

abbrev Ray := Nat × Nat
abbrev Paid (ray : Ray) := ∀ k : Nat, Witness (source (ray.1 + ray.2*k))
abbrev Page := { cs : List Coupon // ∀ c ∈ cs, Verified c.entry }
abbrev Sealed := {ray : Ray // Paid ray}

def direct (page : Page) : List Ray :=
  (page.val.filter (fun c => decide (c.entry.signs = 3))).map (fun c => (c.entry.first,c.entry.stride))

theorem direct_paid {p : Page} {r : Ray} (mem : r ∈ direct p) : Paid r := by
  obtain ⟨c, good, rfl⟩ := List.mem_map.mp mem
  obtain ⟨member, bits⟩ := List.mem_filter.mp good
  have signs : c.entry.signs = 3 := of_decide_eq_true bits
  have price := p.property c member
  exact Row314Exact30RegisteredPages.pair price price ⟨0,1,by simp,by simp⟩
    ⟨0,1,by simp,by simp⟩ (by rw [signs]; decide) (by rw [signs]; decide)

def domains (book : List Page) (extra : List Sealed) : List Ray :=
  book.flatMap direct ++ extra.map Subtype.val

/-- Membership asks only whether a native parameter belongs to one of the finite arithmetic rays. -/
def On (rays : List Ray) (t : Nat) : Prop :=
  ∃ ray ∈ rays, ∃ k : Nat, t = ray.1 + ray.2*k

theorem witness {book : List Page} {extra : List Sealed} {t : Nat}
    (h : On (domains book extra) t) : Witness (source t) := by
  obtain ⟨r,hr,k,rfl⟩ := h
  rcases List.mem_append.mp hr with hd | hp
  · obtain ⟨p,_,h⟩ := List.mem_flatMap.mp hd
    exact direct_paid h k
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp hp
    exact p.property k

theorem original {book : List Page} {extra : List Sealed} {t : Nat}
    (h : On (domains book extra) t) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex t))) :
    ThreeLowPairRank.Q P (buyer (markedIndex t)) := at_buyer (witness h) inv prior

#print axioms direct_paid
#print axioms witness
#print axioms original
end CollatzConjecture.Row314Exact30CoupledRays
