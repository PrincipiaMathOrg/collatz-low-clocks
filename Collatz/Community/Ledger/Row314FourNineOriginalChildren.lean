import Collatz.Community.Ledger.Row314CommonFourRowBlocks
import Collatz.Community.Ledger.Row314NativeProgressionSplit

namespace CollatzConjecture.Row314FourNineOriginalChildren
open Row314Common13Original (SignedRow rows)
open Row314Common13Phases (modulus rawBuyer)
open Row314CommonFourModNine (Parent Fits OddSources native29)
open Row314CommonFourRowBlocks (word maps block)
open Row314RunOneSourceOriginalClient (Witness)

abbrev Paid (r m : Nat) := ∀ k, Witness (native29 (r + m*k))
abbrev parent : Parent := ⟨4, 9, 2⟩

/-- The nine even-source receipts used by the original 22 modulo 27 replay. -/
structure TwentyTwo : Prop where
  first : Paid 11 81
  a : Paid 38 243
  b : Paid 119 243
  c : Paid 200 243
  d : Paid 65 729
  e : Paid 308 729
  f : Paid 551 729
  g : Paid 146 243
  h : Paid 227 243

private theorem join (r m : Nat) (a : Paid r (3*m))
    (b : Paid (r+m) (3*m)) (c : Paid (r+m+m) (3*m)) : Paid r m :=
  Row314NativeProgressionSplit.join (P := fun n => Witness (native29 n)) r m a b c

theorem even22 (book : TwentyTwo) : Paid 11 27 :=
  join 11 27 book.first (join 38 81 book.a book.b book.c)
    (join 65 81 (join 65 243 book.d book.e book.f) book.g book.h)

theorem even4 (four : Paid 2 81) (fiftyEight : Paid 29 81)
    (thirtyOne : Paid 56 81) : Paid 2 27 := join 2 27 four fiftyEight thirtyOne

theorem even13 (forty : Paid 20 81) (thirteen : Paid 47 81)
    (sixtySeven : Paid 74 81) : Paid 20 27 := join 20 27 forty thirteen sixtySeven

theorem even (four : Paid 2 27) (twentyTwo : Paid 11 27) (thirteen : Paid 20 27) :
    Paid 2 9 := join 2 9 four twentyTwo thirteen

private theorem addresses (a : SignedRow) (mem : a ∈ rows) : maps parent a = true := by
  have chart : rows.all (maps parent) = true := by decide +kernel
  exact List.all_eq_true.mp chart a mem

/-- Every original phase in each of the 37 rows on the selected residue modulo 9. -/
theorem original (odd : OddSources) (four : Paid 2 27) (twentyTwo : Paid 11 27)
    (thirteen : Paid 20 27) (a : SignedRow) (row : a ∈ rows) (j : Fin modulus) (n : Nat)
    {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer a (block parent a j n))) :
    ThreeLowPairRank.Q P (rawBuyer a (block parent a j n)) := by
  have valid : Fits parent := by decide +kernel
  have right := (of_decide_eq_true (addresses a row)).2
  apply Row314CommonFourModNine.original parent valid odd (even four twentyTwo thirteen)
    a row (block parent a j n) _ inv prior
  intro _
  rw [block,Nat.add_mul_div_left _ _ (by decide : 0 < modulus),Nat.div_eq_of_lt j.isLt,Nat.zero_add]
  calc
    _ = ((a.offset+a.stride*word parent a) + parent.period*(a.stride*n))%parent.period := by
      congr 1
      ring
    _ = parent.residue := by rw [Nat.add_mul_mod_self_left]; exact right

#print axioms even22
#print axioms even4
#print axioms even13
#print axioms even
#print axioms original
end CollatzConjecture.Row314FourNineOriginalChildren
