import Collatz.Community.Ledger.Row314CommonRawOriginal
import Collatz.Community.Ledger.Row314Raw53WindowReceipt
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.Row314CommonWindowOriginal

open Function
open Row314Common13Original (sourceIndex)
open Row314CommonRawOriginal (Paid)
open Row314RegisteredCarryCharts (source)
open Row314DirectAffineCoupons (val)
open Row314Raw53WindowReceipt (Entry origin upper checked accepts)
open Row314SignedCarryBuyer (Crest Sign)

/-- At the common original index the upper head has valuation one and terminal unit three. -/
theorem upper_crest (v : Nat) :
    Crest (shortcutStep^[24] (9 * val source (sourceIndex v) - 1)) 3 := by
  have form : 9 * val source (sourceIndex v) - 1 =
      2463641338049 + 8916100448256 * sourceIndex v := by
    unfold val source
    omega
  rw [form, Row314AffineWordReplay.sound 24 2463641338049 8916100448256
      234117510857 847288609443 (by decide +kernel)]
  unfold sourceIndex
  refine ⟨1, (234117510857 + 847288609443 * (40296 + 65536 * v) + 1) / 2, ?_, ?_, ?_⟩ <;>
    norm_num <;> omega

/-- Read a real Window receipt at its original page index and pay every lift of a common residue. -/
theorem slot (page : List Entry) (verified : page.all checked = true) (i : Fin page.length)
    (r m a b : Nat) (coordinates : origin page[i.val] = (a, m))
    (sign : upper page[i.val] ≠ .minus) (first : sourceIndex r = a + m * b) (k : Nat) :
    Paid (sourceIndex (r + m * k)) := by
  have addr : sourceIndex (r + m * k) = a + m * (b + 65536 * k) := by
    calc
      sourceIndex (r + m * k) = sourceIndex r + m * (65536 * k) := by unfold sourceIndex; ring
      _ = _ := by rw [first]; ring
  have hit : accepts page[i.val] (sourceIndex (r + m * k)) := by
    refine ⟨b + 65536 * k, ?_, ?_⟩
    · rw [coordinates]
      exact addr
    · cases h : upper page[i.val] with
      | minus => exact False.elim (sign h)
      | zero => trivial
      | plus => exact upper_crest _
  intro P inv below
  exact Row314Raw53WindowReceipt.selected _ (List.all_eq_true.mp verified _ (List.getElem_mem i.isLt))
    _ hit inv below

end CollatzConjecture.Row314CommonWindowOriginal

#print axioms CollatzConjecture.Row314CommonWindowOriginal.upper_crest
#print axioms CollatzConjecture.Row314CommonWindowOriginal.slot
