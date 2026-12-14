import Collatz.Community.Ledger.Row314PrimitiveJointFrontier
import Collatz.Community.Ledger.Row314BatchFloorDoubling

/-!
Same-source terminal discount eligibility and its Floor specialization.

For a guarded companion-five source `h` in the original Residual (arbitrary `Extra`),
an actual selected OwnOne terminal `d` of `h` is Discounted at the same source as soon as
`2^35 * parent h ≤ d` or `d` is off the Foot, and always when `parent h` is in the Floor.
Only `res.1` and `res.2.1` of the Residual are used for the source upper bound, so no
inclusion of `Row314BatchPointed.Extra` into `Extra` is needed.
-/

namespace CollatzConjecture.Row314TerminalDiscountEligibility
open ThreeHeightSixGateCertificates (value)
open Row314CommonRank (Guard parent)
open Row314BatchSiblingCircuits (stock)
open Row314GradedTerminalAudit (bounds_safe)
open ThreeRow224Closed (scale)
open private oneLower from Collatz.Community.Ledger.Row314BatchSiblingCircuits
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
open private live_of_guard from Collatz.Community.Ledger.Row314OwnTwoLift
set_option maxRecDepth 40000
set_option exponentiation.threshold 4096

/-- `fiveUpper` at an arbitrary `Extra`: only the Tight and non-special parts are used. -/
private theorem source_upper {Extra : ℕ → Prop} {h : ℕ} (gd : Guard h)
    (res : Row314CostedPointed.Residual Row314FootRank.high
      Row314TwoFamilyIndependentPointed.fee
      Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep Extra h) (five : h%8=7) :
    stock (parent h) ≤ 2^65*parent h := by
  have keep : Row314TwoFamilyIndependentPointed.Keep (parent h) := by
    rcases res.1 with ⟨one,_⟩ | ⟨_,k⟩
    · omega
    · exact k
  have phase : parent h % 2304=2098 := by unfold parent; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (parent h) := by
    have ns := res.2.1
    unfold Row314OwnThreeFourFive.Raised parent
    omega
  change ThreeRow314Price.weight scale _ _ _ ≤ _
  rw [ThreeRow314Price.at_open314 (live_of_guard gd) (by omega),
    Row314TwoFamilyPrice.off_six _ (by omega),Row314FlexiblePrice.at_not_one _ (by omega)]
  apply Nat.mul_le_mul_right
  rcases (Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp keep with floor | middle
  · rw [Row314StratifiedPrice.at_floor _ phase nr keep floor]; decide
  exact Row314StratifiedPrice.at_middle _ phase nr keep middle

/-- An actual terminal is at least a fifth of its source parent. -/
private theorem source_lower {h d : ℕ} (five : h%8=7)
    (used : Row314CostedPointed.terminal h d) : parent h ≤ 5*d := by
  obtain ⟨⟨i,c,z⟩,chosen,u,_⟩ := used
  obtain ⟨_,selected,hdr,addr,_⟩ := Row314CompFiveLocate.pick_spec (h/8)
  rw [chosen] at selected
  cases Option.some.inj selected
  obtain ⟨_,_,size⟩ := Row314ActualTerminalBounds.bounds bounds_safe u hdr
  have phys : value c.form z=parent h := addr.trans (by unfold parent; omega)
  rw [phys] at size
  exact size

theorem terminal_discounted {Extra : ℕ → Prop} {h d : ℕ}
    (gd : Row314CommonRank.Guard h)
    (res : Row314CostedPointed.Residual Row314FootRank.high
      Row314TwoFamilyIndependentPointed.fee
      Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep Extra h)
    (five : h%8=7) (own : Row314OwnTwoLift.OwnOne d)
    (used : Row314CostedPointed.terminal h d)
    (eligible : 2^35*Row314CommonRank.parent h ≤ d ∨ ¬Row314FootRank.Foot d) :
    Row314CostedPointed.Discounted Row314FootRank.high
      Row314TwoFamilyIndependentPointed.fee
      Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep Extra d := by
  have up := source_upper gd res five
  have expensive : stock (parent h) ≤ stock d := by
    rcases eligible with large | off
    · calc _ ≤ 2^65*parent h := up
        _ = 2^30*(2^35*parent h) := by rw [←Nat.mul_assoc]; rfl
        _ ≤ 2^30*d := Nat.mul_le_mul_left _ large
        _ ≤ _ := oneLower d own.1
    · have low := source_lower five used
      have far := Row314ActualTerminalBounds.outside_stock own off
      omega
  exact ⟨own,h,gd,res,five,used,expensive⟩

theorem terminal_discounted_of_floor {Extra : ℕ → Prop} {h d : ℕ}
    (gd : Row314CommonRank.Guard h)
    (res : Row314CostedPointed.Residual Row314FootRank.high
      Row314TwoFamilyIndependentPointed.fee
      Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep Extra h)
    (five : h%8=7) (own : Row314OwnTwoLift.OwnOne d)
    (used : Row314CostedPointed.terminal h d)
    (floor : Row314StratifiedPrice.Floor Row314LocalizedFootprints.LowDonors
      (Row314CommonRank.parent h)) :
    Row314CostedPointed.Discounted Row314FootRank.high
      Row314TwoFamilyIndependentPointed.fee
      Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep Extra d := by
  have low := source_lower five used
  have phase : parent h%2304=2098 := by unfold parent; omega
  have nr : ¬Row314OwnThreeFourFive.Raised (parent h) := by
    have ns := res.2.1
    unfold Row314OwnThreeFourFive.Raised parent
    omega
  have unit : stock (parent h)=parent h := stock_floor phase nr floor
  have high := oneLower d own.1
  refine ⟨own,h,gd,res,five,used,?_⟩
  change stock (parent h) ≤ stock d
  rw [unit]
  omega

#print axioms terminal_discounted
#print axioms terminal_discounted_of_floor
end CollatzConjecture.Row314TerminalDiscountEligibility
