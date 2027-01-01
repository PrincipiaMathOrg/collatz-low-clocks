import Collatz.Community.Ledger.FifthBatchPhysical
import Collatz.Community.Ledger.OriginalPriceInjectionCore
namespace CollatzConjecture.OriginalH1PriceInjection
open Row314CommonRank (Guard parent)
open Row314OwnOneFullGradeTable (grade)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield Donors)
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314FootRank (factor idx low)
open Row314CostedPointed (K)
open FifthBatchPhysical (cost stock)
open private live_of_guard from Collatz.Community.Ledger.Row314CommonRank

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
private theorem grade_shape (v : ℕ) : factor v=2^((95+32*min 15 v)+1) := by
  unfold factor
  exact congrArg (fun k : ℕ=>2^k) (by omega)

theorem fee_shape {b : ℕ} (row : b%576=82) : ∃ j,fee b=2^(j+1) := by
  change ∃ j,Row314TwoFamilyPrice.price CheapSix Shield LowDonors Donors grade b=2^(j+1)
  rw [Row314TwoFamilyPrice.off_six grade (by omega)]
  by_cases keep : Shield b
  · exact ⟨29,Row314FlexiblePrice.at_low grade row keep⟩
  · refine ⟨95+32*min 15 (grade (idx b)),?_⟩
    rw [Row314FlexiblePrice.at_grade grade row keep]
    exact grade_shape _

theorem shape (extra : ℕ→Prop) {h : ℕ} (guard : Guard h) (row : parent h%576=82) :
    cost extra (parent h)=parent h ∨ ∃ j,cost extra (parent h)=K*(2^(j+1)*parent h) := by
  classical
  by_cases marked : Row314CostedPointed.Discounted Row314FootRank.high fee Shield Keep extra (parent h)
  · exact .inl (Row314CostlyTerminalLift.at_discount marked)
  have base : cost extra (parent h)=K*stock (parent h) := Row314CostlyTerminalLift.at_retained marked
  have phys : stock (parent h)=fee (parent h)*parent h :=
    ThreeRow314Price.at_open314 (live_of_guard guard) (by unfold parent;omega)
  obtain ⟨j,eq⟩:=fee_shape row
  exact .inr ⟨j,by rw [base,phys,eq]⟩
theorem injective (extra : ℕ→Prop) {g h : ℕ} (ga : Guard g) (ha : Guard h)
    (gr : parent g%576=82) (hr : parent h%576=82)
    (equal : cost extra (parent g)=cost extra (parent h)) : parent g=parent h :=
  OriginalPriceInjectionCore.injective (Nat.succ_pos _) (by omega) (by omega)
    (shape extra ga gr) (shape extra ha hr) equal
#print axioms fee_shape
#print axioms shape
#print axioms injective
end CollatzConjecture.OriginalH1PriceInjection
