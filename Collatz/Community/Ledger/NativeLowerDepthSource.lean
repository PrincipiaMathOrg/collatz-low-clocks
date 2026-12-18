import Collatz.Community.Ledger.NativeLowerDepthProfile
import Collatz.Community.Ledger.NativeLowerDepthTerminals
import Collatz.Community.Ledger.Lower16NodeShape
import Collatz.Community.Ledger.HeavyLockOriginalSourceBounds
import Collatz.Community.Ledger.HeavyLockOriginalPrice
namespace CollatzConjecture.NativeLowerDepthSource
open NativeLowerDepthProfileData (buyers Covered)
open Row314CommonRank (parent)
open HeavyLockOriginalPrice (cost Mark)
open Row314TwoFamilyIndependentFootprints (Shield)
open private Callback Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
def E (b : ℕ) := 37+243*(b/576)
theorem address {b : ℕ} (inBook : Covered b) :
    (191102976,b%191102976)∈NativeLowerDepthTerminals.charts :=by
  have audit : buyers.all (fun f=>decide
      (f.2%191102976=0 ∧ (191102976,f.1%191102976)∈NativeLowerDepthTerminals.charts))=true :=by decide +kernel
  obtain ⟨f,mem,k,rfl⟩:=inBook
  obtain ⟨step,hit⟩:=of_decide_eq_true (List.all_eq_true.mp audit f mem)
  simpa [Nat.add_mod,Nat.mul_mod,step] using hit

theorem no_mark {b : ℕ} (inBook : Covered b) (extra : ℕ→Prop) : ¬Mark extra b :=by
  rintro ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩
  exact NativeLowerDepthTerminals.avoids used (address inBook) rfl

theorem split {h : ℕ} (cb : Callback h) (deep : 65536∣E (parent h)) :
    (Covered (parent h) ∧ Shield (parent h)) ∨
      (Mark Extra (parent h) ∧ ∃ z, parent h=2223208050643090+5135673858195456*z) :=by
  have own:=(HeavyLockOriginalSourceBounds.geometry cb).1
  have row : parent h=82+576*(parent h/576) :=by omega
  have locked := (Lower16LockData.address (parent h/576)).mp deep
  rw [←row] at locked
  rcases cb with ⟨res,one⟩|marked
  · rcases res.1 with ⟨_,shield⟩|⟨five,_⟩
    · exact .inl ⟨NativeLowerDepthProfile.shield shield locked,shield⟩
    · have ph:=one.1
      unfold parent at ph
      omega
  · refine .inr ⟨marked,?_⟩
    obtain ⟨_,k,_,res,five,hit,_⟩:=marked
    have keep : Lower16LockPhysical.Keep (parent k) :=by
      rcases res.1 with ⟨even,_⟩|⟨_,yes⟩
      · omega
      · exact yes
    obtain ⟨z,eq,_⟩:=Lower16NodeShape.selected five hit locked keep
    exact ⟨z,eq⟩
theorem priced {h : ℕ} (cb : Callback h) (inBook : Covered (parent h)) (shield : Shield (parent h)) (extra : ℕ→Prop) :
    cost extra (parent h)=Row314CostedPointed.K*(2^30*parent h) :=by
  classical
  exact (Row314CostlyTerminalLift.at_retained (no_mark inBook extra)).trans
    (congrArg (fun x=>Row314CostedPointed.K*x) (shield_stock (HeavyLockOriginalSourceBounds.geometry cb).1 shield))
#print axioms no_mark
#print axioms split
#print axioms priced
end CollatzConjecture.NativeLowerDepthSource
