import Collatz.Community.Ledger.NativeLowerClockProfile

import Collatz.Community.Ledger.HeavyLockOriginalPrice
import Collatz.Community.Ledger.HeavyLockOriginalSourceBounds
namespace CollatzConjecture.NativeLowerClockPrice
open Row314CommonRank (parent)
open Row314TwoFamilyIndependentFootprints (Shield)
open HeavyLockOriginalPrice (cost Mark)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
def E (b : ℕ) := 112+729*(b/576)
set_option maxHeartbeats 4000000

theorem facts {h : ℕ} (cb : Callback h) (hi : 65536∣E (parent h)) :
    NativeLowerClockProfileData.Locked (parent h) ∧ Shield (parent h) ∧ (parent h)%576=82 :=by
  have own:=(HeavyLockOriginalSourceBounds.geometry cb).1
  have row : parent h=82+576*(parent h/576) :=by
    have eq:=Nat.mod_add_div (parent h) 576
    rw [own] at eq
    exact eq.symm
  have locked:=HeavyLockDeepCallback.deep (side:=false) hi
  rw [←row] at locked
  exact ⟨locked,HeavyLockDeepCallback.old_source cb locked,own⟩

theorem geometry {h : ℕ} (cb : Callback h) (hi : 65536∣E (parent h)) :
    NativeLowerClockProfileData.Covered (parent h) :=by
  obtain ⟨hit,shield,_⟩:=facts cb hi
  exact NativeLowerClockProfile.shield shield hit

theorem priced {h : ℕ} (cb : Callback h) (hi : 65536∣E (parent h)) (extra : ℕ→Prop) :
    cost extra (parent h)=Row314CostedPointed.K*(2^30*parent h) :=by
  classical
  obtain ⟨hit,shield,own⟩:=facts cb hi
  have clear : ¬Mark extra (parent h) :=HeavyLockDeepCallback.unmarked (side:=false) hit
  exact (Row314CostlyTerminalLift.at_retained clear).trans
    (congrArg (fun x=>Row314CostedPointed.K*x) (shield_stock own shield))

theorem locates {h : ℕ} (cb : Callback h) (hi : 65536∣E (parent h)) :
    ∃ z,parent h=2614952641471570+4333224817852416*z :=by
  obtain ⟨f,mem,z,eq⟩:=geometry cb hi
  simp only [NativeLowerClockProfileData.buyers,List.mem_singleton] at mem
  subst f
  exact ⟨z,eq⟩
#print axioms locates
#print axioms priced
end CollatzConjecture.NativeLowerClockPrice
