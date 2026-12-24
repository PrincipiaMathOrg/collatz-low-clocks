import Collatz.Community.Ledger.Row314Exact30WalletPage

namespace CollatzConjecture.Row314Exact30SignedPageUnion

open Row314Exact30WalletPage (Coupon)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30InteriorBuyer (at_buyer markedIndex)
open Row314Exact30OriginalClient (buyer)

/-- A loan covers the least element and the whole step of a progression. -/
def covers (r m s : Nat) (c : Coupon) : Bool :=
  let a := c.entry.first
  let b := c.entry.stride
  decide (r = a + b*((r-a)/b)) && decide (m = b*(m/b)) && c.entry.signs.testBit s

def available (pages : List (List Coupon)) (r m s : Nat) : Bool :=
  pages.any (fun page => page.any (covers r m s))

theorem choose {pages : List (List Coupon)} {r m s : Nat}
    (h : available pages r m s = true) :
    ∃ page ∈ pages, ∃ c ∈ page,
      (∃ i j, r = c.entry.first + c.entry.stride*i ∧ m = c.entry.stride*j) ∧
      c.entry.signs.testBit s = true := by
  obtain ⟨page, hp, hit⟩ := List.any_eq_true.mp h
  obtain ⟨c, hc, good⟩ := List.any_eq_true.mp hit
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at good
  exact ⟨page, hp, c, hc, ⟨_, _, good.1.1, good.1.2⟩, good.2⟩

theorem original {pages : List (List Coupon)} {r m : Nat}
    (verified : ∀ page ∈ pages, ∀ c ∈ page, Verified c.entry)
    (contract : available pages r m 0 = true) (extend : available pages r m 1 = true)
    (k : Nat) {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex (r+m*k)))) :
    ThreeLowPairRank.Q P (buyer (markedIndex (r+m*k))) := by
  obtain ⟨pos,hp,up,hu,iu,su⟩ := choose extend
  obtain ⟨neg,hn,lo,hl,il,sl⟩ := choose contract
  exact at_buyer (Row314Exact30RegisteredPages.pair (verified pos hp up hu)
    (verified neg hn lo hl) iu il su sl k) inv prior

#print axioms choose
#print axioms original
end CollatzConjecture.Row314Exact30SignedPageUnion
