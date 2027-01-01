import Collatz.Community.Ledger.Row314Shared32DirectBook
import Collatz.Community.Ledger.Row314Shared54Floor000

namespace CollatzConjecture.Row314Shared32Reverse52382
open Row314Shared32DirectBook (Price Entry Span check markedBuyer)
open Row314DirectAffineCoupons (val)
open Row314RunOneSourceOriginalClient (Witness)

private def wallet : Price := ⟨(372019762,1207959552),1, by
  intro k
  simpa only [val,Nat.one_mul] using Row314Shared54Coupons.wallet7 k⟩

private def ticket : Entry :=
  ⟨52382,59049,0,1072434695179731963462914,1208925819614629174706176,false,107⟩

theorem whole : Span 52382 59049 :=
  Row314Shared32DirectBook.span (prices := #[wallet]) (c := ticket) (by decide +kernel)

theorem cofactor (k : Nat) :
    Witness (val Row314Shared32DirectBook.source (2768636+4782969*k)) := by
  have eqn : 2768636+4782969*k=52382+59049*(46+81*k) := by omega
  rw [eqn]
  exact whole _

theorem original (k : Nat) {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (markedBuyer (52382+59049*k))) :
    ThreeLowPairRank.Q P (markedBuyer (52382+59049*k)) :=
  Row314Shared32DirectBook.original (whole k) inv prior

#print axioms whole
#print axioms cofactor
#print axioms original
end CollatzConjecture.Row314Shared32Reverse52382
