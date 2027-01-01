import Collatz.Community.Ledger.Row314Shared32DirectSections
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Floor000
import Collatz.Community.Ledger.Row314Shared54Floor001

namespace CollatzConjecture.Row314Shared32DirectFirstFour
open Row314Shared32DirectBook (Span Price Entry check markedBuyer)
open Row314Shared32DirectSections (lookup section_paid)
open Row314DirectAffineCoupons (val)
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

private def p0 : Price := ⟨(372019762,1207959552),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 k⟩
private def p1 : Price := ⟨(161613874,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet28 k⟩
private def p2 : Price := ⟨(6531993298,9663676416),(2^30),by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry11 k⟩
private def p3 : Price := ⟨(269733682,301989888),1,by
  intro k
  simpa only [val,Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet24 k⟩
private def prices : Array Price := #[p0, p1, p2, p3]
private def entries : Array Entry := #[
  ⟨49,243,0,478084794364101969394,2361183241434822606848,false,98⟩,
  ⟨73,243,1,177822019367193951775,590295810358705651712,true,94⟩,
  ⟨188,243,2,892929919764976210,1152921504606846976,false,90⟩,
  ⟨202,243,3,491188931039099421202,590295810358705651712,true,94⟩]

private theorem paths : ∀ i : Fin entries.size, check prices entries[i.val] = true := by decide +kernel

private def cover49_243 : Row314OriginalTernaryCover.Cover := (.leaf 0)
theorem sector49_243 : Span 49 243 := section_paid cover49_243 paths (by decide +kernel)
theorem original49 (k : Nat) {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (low : Row314CommonRank.Below Row314CriticalOriginal.old P (markedBuyer (49+243*k))) :
    ThreeLowPairRank.Q P (markedBuyer (49+243*k)) := Row314Shared32DirectBook.original (sector49_243 k) inv low
#print axioms original49
private def cover73_243 : Row314OriginalTernaryCover.Cover := (.leaf 1)
theorem sector73_243 : Span 73 243 := section_paid cover73_243 paths (by decide +kernel)
theorem original73 (k : Nat) {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (low : Row314CommonRank.Below Row314CriticalOriginal.old P (markedBuyer (73+243*k))) :
    ThreeLowPairRank.Q P (markedBuyer (73+243*k)) := Row314Shared32DirectBook.original (sector73_243 k) inv low
#print axioms original73
private def cover188_243 : Row314OriginalTernaryCover.Cover := (.leaf 2)
theorem sector188_243 : Span 188 243 := section_paid cover188_243 paths (by decide +kernel)
theorem original188 (k : Nat) {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (low : Row314CommonRank.Below Row314CriticalOriginal.old P (markedBuyer (188+243*k))) :
    ThreeLowPairRank.Q P (markedBuyer (188+243*k)) := Row314Shared32DirectBook.original (sector188_243 k) inv low
#print axioms original188
private def cover202_243 : Row314OriginalTernaryCover.Cover := (.leaf 3)
theorem sector202_243 : Span 202 243 := section_paid cover202_243 paths (by decide +kernel)
theorem original202 (k : Nat) {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (low : Row314CommonRank.Below Row314CriticalOriginal.old P (markedBuyer (202+243*k))) :
    ThreeLowPairRank.Q P (markedBuyer (202+243*k)) := Row314Shared32DirectBook.original (sector202_243 k) inv low
#print axioms original202
#print axioms sector49_243
end CollatzConjecture.Row314Shared32DirectFirstFour
