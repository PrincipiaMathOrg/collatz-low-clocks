import Collatz.Community.Ledger.Row314Exact30WalletPage

namespace CollatzConjecture.Row314Exact30FullSignPage

open Row314Exact30WalletPage (Coupon)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30InteriorBuyer (markedIndex at_buyer)
open Row314Exact30OriginalClient (buyer)

def ranges (cs : List Coupon) : List (Nat × Nat) :=
  (cs.filter (fun c => c.entry.signs == 3)).map (fun c => (c.entry.first,c.entry.stride))

/-- Membership in the full-sign roster suffices at every natural cofactor. -/
theorem original {cs : List Coupon} (verified : ∀ c ∈ cs, Verified c.entry)
    {r m : Nat} (mem : (r,m) ∈ ranges cs) (k : Nat) {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex (r+m*k)))) :
    ThreeLowPairRank.Q P (buyer (markedIndex (r+m*k))) := by
  obtain ⟨c, inside, eqn⟩ := List.mem_map.mp mem
  obtain ⟨hc, hs⟩ := List.mem_filter.mp inside
  have signs : c.entry.signs = 3 := by simpa using hs
  have base : c.entry.first = r := congrArg Prod.fst eqn
  have step : c.entry.stride = m := congrArg Prod.snd eqn
  apply at_buyer _ inv prior
  apply Row314Exact30RegisteredPages.pair (verified c hc) (verified c hc)
  · exact ⟨0,1,by simp only [base,Nat.mul_zero,Nat.add_zero],by simp only [step,Nat.mul_one]⟩
  · exact ⟨0,1,by simp only [base,Nat.mul_zero,Nat.add_zero],by simp only [step,Nat.mul_one]⟩
  · rw [signs]; decide
  · rw [signs]; decide

#print axioms original
end CollatzConjecture.Row314Exact30FullSignPage
