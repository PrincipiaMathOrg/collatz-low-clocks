import Collatz.Community.Ledger.WalletAffineCashCount
namespace CollatzConjecture.WalletCashDiscrepancy
open Finset
open WalletPairedWords (Arm val)
open WalletMergeClasses (atDepth)
open WalletAffineCashCount (depth exceptional)
def Charge (p q : Arm) (d r C : ℕ) := ∀ n,let t:=r+2^d*n
  shortcutStep^[d] (val p t)=shortcutStep^[d] (val q t) ∧ C*shortcutStep^[d] (val p t)<t
noncomputable def unpaid (p q : Arm) (d C : ℕ) : Finset ℕ:=by
  classical
  exact (range (2^d)).filter fun r=>¬Charge p q d r C
def separate (p q : Arm) (d : ℕ) := (range (2^d)).filter fun r=>¬atDepth p.base p.slope q.base q.slope d r
theorem same_iff (p q : Arm) (d r : ℕ) :
    (∀ n,shortcutStep^[d] (val p (r+2^d*n))=shortcutStep^[d] (val q (r+2^d*n))) ↔ atDepth p.base p.slope q.base q.slope d r:=by
  constructor
  · intro same;apply (WalletMergeClasses.exact (u:=p.base) (a:=p.slope) (v:=q.base) (b:=q.slope) (d:=d) (r:=r) p.odd q.odd (by decide : Odd (1:ℕ))).mp
    exact ⟨0,d,fun n _=>⟨d,le_rfl,by simpa only [Nat.mul_one,WalletPairedWords.val] using same n⟩⟩
  · intro hit n;simpa only [Nat.mul_one,WalletPairedWords.val] using WalletMergeClasses.all hit 1 n
theorem sandwich (p q : Arm) (l C : ℕ) (large : C*(p.base+p.slope+2^l)<2^(2*l)) :
    (separate p q (depth l)).card ≤ (unpaid p q (depth l) C).card ∧
    (unpaid p q (depth l) C).card ≤ (separate p q (depth l)).card + (2^(79*l)+2^(78*l)) :=by
  classical
  have small : separate p q (depth l) ⊆ unpaid p q (depth l) C:=by
    intro r bad
    obtain ⟨rb,no⟩:=mem_filter.mp bad
    exact mem_filter.mpr ⟨rb,fun paid=>no ((same_iff ..).mp (fun n=>(paid n).1))⟩
  have cover : unpaid p q (depth l) C ⊆ separate p q (depth l) ∪ exceptional p l:=by
    intro r used
    obtain ⟨rb,no⟩:=mem_filter.mp used
    by_cases cr : r∈exceptional p l
    · exact mem_union_right _ cr
    · apply mem_union_left;apply mem_filter.mpr;refine ⟨rb,?_⟩;intro ok
      exact no (fun n=>⟨(same_iff ..).mpr ok n,WalletAffineCashCount.all_cash p l C r (mem_range.mp rb) cr large n⟩)
  exact ⟨card_le_card small,(card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_left (WalletAffineCashCount.count ..) _))⟩
#print axioms sandwich
end CollatzConjecture.WalletCashDiscrepancy
