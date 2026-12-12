import Collatz.Community.Ledger.Row314DirectChainCut
import Collatz.Community.Ledger.Row314ThreeFloorBook1
import Collatz.Community.Ledger.Row314ThreeFloorBook2
import Collatz.Community.Ledger.Row314ThreeFloorBook3
import Collatz.Community.Ledger.Row314ThreeFloorBook4
import Collatz.Community.Ledger.Row314ThreeFloorBook5
import Collatz.Community.Ledger.Row314ThreeFloorBook6

/-! # The 191 three-Floor-gate progressions cut from the current Middle callback

The 191 exact three-helper chains of n-46005d0a2c (data of @mali; `Row314ThreeFloorBook1..6`)
are `Row314DirectChainCut.Good`: valid and small (landed), every helper in a DirectSupport ticket
ray and every caller form safe on row 314 (decided here). Hence every caller progression is cut
from `Row314MiddleFootprints.Remaining` at the current rank.
-/

namespace CollatzConjecture.Row314ThreeFloorCut
open AffineHelperChain (Chain)
open Row314DirectChainCut (Hops Caller Good)

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def book : List Chain :=
  Row314ThreeFloorBook1.book ++ Row314ThreeFloorBook2.book ++ Row314ThreeFloorBook3.book ++
    Row314ThreeFloorBook4.book ++ Row314ThreeFloorBook5.book ++ Row314ThreeFloorBook6.book

theorem book_valid : ∀ C ∈ book, C.Valid ∧ C.Small := by
  intro C h
  simp only [book, List.mem_append, or_assoc] at h
  rcases h with h|h|h|h|h|h
  · exact Row314ThreeFloorBook1.book_valid C h
  · exact Row314ThreeFloorBook2.book_valid C h
  · exact Row314ThreeFloorBook3.book_valid C h
  · exact Row314ThreeFloorBook4.book_valid C h
  · exact Row314ThreeFloorBook5.book_valid C h
  · exact Row314ThreeFloorBook6.book_valid C h

theorem book_hops : ∀ C ∈ book, Hops C = true := by decide +kernel

theorem book_callers : ∀ C ∈ book, Caller C = true := by decide +kernel

theorem good : Good book := fun C h =>
  ⟨(book_valid C h).1, (book_valid C h).2, book_hops C h, book_callers C h⟩

theorem remaining_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314MiddleFootprints.Remaining L P ↔ Row314DirectChainCut.Remaining book L P :=
  Row314DirectChainCut.remaining_iff good inv L

theorem open_steps_iff_remaining {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Row314DirectChainCut.Remaining book L ReachesOne :=
  Row314DirectChainCut.open_steps_iff_remaining good big

#print axioms good
#print axioms open_steps_iff_remaining
end CollatzConjecture.Row314ThreeFloorCut
