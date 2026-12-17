import Collatz.Community.Ledger.Row314RunFive16Origins
import Collatz.Community.Ledger.Row314RunFive16Keep
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

namespace CollatzConjecture.Row314RunFive16Unmarked

/-- A selected companion-five source of this buyer cannot satisfy the retained-source guard. -/
theorem no_discount (extra : ℕ → Prop) (w : ℕ) :
    ¬Row314CostedPointed.Discounted Row314FootRank.high
      Row314TwoFamilyIndependentPointed.fee Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep extra (425851282+1207959552*w) := by
  rintro ⟨_,h,_,residual,five,terminal,_⟩
  obtain ⟨p,mem,k,address⟩ := Row314RunFive16Origins.source_candidates five terminal
  rcases residual.1 with ⟨even,_⟩ | ⟨_,kept⟩
  · omega
  · change Row314TwoFamilyIndependentPointed.Keep (Row314CommonRank.parent h) at kept
    rw [address] at kept
    exact Row314RunFive16Keep.source_not_keep mem k kept

#print axioms no_discount
end CollatzConjecture.Row314RunFive16Unmarked
