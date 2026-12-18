import Collatz.Community.Ledger.Row314Exact30InteriorBuyer
import Collatz.Community.Ledger.Row314Common13Interior

namespace CollatzConjecture.Row314Exact30SecondBook

open Row314DirectAffineCoupons
open Row314Exact30InteriorBuyer (Ticket owner at_buyer markedIndex)
open Row314Exact30OriginalClient (buyer)
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def donor (c : Ticket) : Form :=
  (290319321394 + 309237645312*c.first, 309237645312*c.stride)

def verified (c : Ticket) : Bool :=
  valid (cut owner c.residue c.period) (donor c) 42 c.clock 1 c.crossed

theorem original (c : Ticket) (ok : verified c = true) (k : Nat)
    {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (markedIndex (c.residue + c.period*k)))) :
    ThreeLowPairRank.Q P (buyer (markedIndex (c.residue + c.period*k))) := by
  have affordable (i : Nat) : stock (val (donor c) i) ≤ 1 * val (donor c) i := by
    have offset : val (donor c) i = 290319321394 + 309237645312*(c.first+c.stride*i) := by
      unfold val donor
      ring
    rw [offset, Row314Common13Interior.wallet, Nat.one_mul]
  have paid := grant affordable ok k
  rw [val_cut] at paid
  exact at_buyer paid inv prior

def first : Ticket :=
  ⟨476, 729, 24135310934157105487, 36893488147419103232, 100, true⟩

theorem physical (k : Nat) {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P
      (buyer (markedIndex (476+729*k)))) :
    ThreeLowPairRank.Q P (buyer (markedIndex (476+729*k))) :=
  original first (by decide +kernel) k inv prior

#print axioms original
#print axioms physical
end CollatzConjecture.Row314Exact30SecondBook
