import Collatz.Community.Ledger.Row314Common13Interior0
import Collatz.Community.Ledger.Row314Common13Interior1
import Collatz.Community.Ledger.Row314Common13Interior2

namespace CollatzConjecture.Row314Common13InteriorBuyer
open Row314Common13Interior (Ticket verified)
open Row314Common13Original (Span SignedRow rows markedBuyer)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def book := (Row314Common13Interior0.book ++ Row314Common13Interior1.book) ++ Row314Common13Interior2.book

theorem checked (c : Ticket) (hc : c ∈ book) : verified c = true := by
  change c ∈ ((Row314Common13Interior0.book ++ Row314Common13Interior1.book) ++ Row314Common13Interior2.book) at hc
  rcases List.mem_append.mp hc with h|h
  · rcases List.mem_append.mp h with h|h
    · exact Row314Common13Interior0.checked c h
    · exact Row314Common13Interior1.checked c h
  · exact Row314Common13Interior2.checked c h

theorem count : book.length = 270 := by decide +kernel

theorem weight : (book.map (fun c => 14348907 / c.m)).sum = 5652 := by decide +kernel

theorem paid (c : Ticket) (hc : c ∈ book) : Span c.r c.m :=
  Row314Common13Interior.span c (checked c hc)

theorem original (row : SignedRow) (inRows : row ∈ rows) (n : ℕ)
    (selected : ∃ c ∈ book, (row.offset+row.stride*n)%c.m=c.r)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (markedBuyer row n)) :
    ThreeLowPairRank.Q P (markedBuyer row n) := by
  obtain ⟨c, member, addr⟩ := selected
  exact Row314Common13Original.signed_of_span row inRows n _ _ (paid c member) addr inv prior

#print axioms count
#print axioms weight
#print axioms original
end CollatzConjecture.Row314Common13InteriorBuyer
