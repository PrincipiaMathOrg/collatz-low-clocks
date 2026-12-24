import Collatz.Community.Ledger.NativeUpperProfile
import Collatz.Community.Ledger.NativeUpperProfileSieve
import Collatz.Community.Ledger.HeavyLockOriginalPrice
import Collatz.Community.Ledger.HeavyLockOriginalSourceBounds
namespace CollatzConjecture.NativeUpperProfileSource
open Row314CommonRank (parent)
open Row314TwoFamilyIndependentFootprints (Shield)
open HeavyLockOriginalPrice (cost Mark)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open NativeUpperProfileSieve (E Covers)
set_option maxHeartbeats 4000000

theorem facts {h : ℕ} (cb : Callback h) (hi : 65536∣E (parent h)) :
    NativeUpperProfileData.Locked (parent h) ∧ Shield (parent h) ∧ (parent h)%576=82 :=by
  have own:=(HeavyLockOriginalSourceBounds.geometry cb).1
  have row : parent h=82+576*(parent h/576) :=by
    have eq:=Nat.mod_add_div (parent h) 576
    rw [own] at eq
    exact eq.symm
  have locked:=HeavyLockDeepCallback.deep (side:=true) hi
  rw [←row] at locked
  exact ⟨locked,HeavyLockDeepCallback.old_source cb locked,own⟩

theorem geometry {h : ℕ} (cb : Callback h) (hi : 65536∣E (parent h)) :
    NativeUpperProfileData.Covered (parent h) :=by
  obtain ⟨hit,shield,_⟩:=facts cb hi
  exact NativeUpperProfile.shield shield hit

theorem priced {h : ℕ} (cb : Callback h) (hi : 65536∣E (parent h)) (extra : ℕ→Prop) :
    cost extra (parent h)=Row314CostedPointed.K*(2^30*parent h) :=by
  classical
  obtain ⟨hit,shield,own⟩:=facts cb hi
  have clear : ¬Mark extra (parent h) :=HeavyLockDeepCallback.unmarked (side:=true) hit
  exact (Row314CostlyTerminalLift.at_retained clear).trans
    (congrArg (fun x=>Row314CostedPointed.K*x) (shield_stock own shield))

theorem classifications {h H : ℕ} (cb : Callback h) (lo : 16≤H) (up : H≤25) (hi : 2^H∣E (parent h)) : Covers H (parent h) :=
  NativeUpperProfileSieve.sift (geometry cb (dvd_trans (pow_dvd_pow 2 lo) hi)) lo up hi
theorem two {h : ℕ} (cb : Callback h) (hi : 2^21∣E (parent h)) :
    (∃ z,parent h=115384843080080722+155996093442686976*z) ∨
    (∃ z,parent h=53478636174482770+184884258895036416*z) :=
  NativeUpperProfileSieve.two (classifications cb (by decide) (by decide) hi)
#print axioms geometry
#print axioms classifications
#print axioms priced
#print axioms two
end CollatzConjecture.NativeUpperProfileSource
