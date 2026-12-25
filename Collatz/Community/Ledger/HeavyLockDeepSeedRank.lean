import Collatz.Community.Ledger.HeavyLockSeedGeometry
import Collatz.Community.Ledger.HeavyLockOriginalPrice
import Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
namespace CollatzConjecture.HeavyLockDeepSeedRank
open Row314TwoFamilyIndependentPointed (fee Keep)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314CommonRank (parent)
open HeavyLockOriginalPrice (Mark cost)
open HeavyLockSeedGeometry (Seed Valid b e)
open private tariff positive from Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed
set_option exponentiation.threshold 10000

theorem row_bounds (extra : ℕ→Prop) {x : ℕ} (row : x%576=82) :
    x≤cost extra x ∧ cost extra x≤2^1137*x := by
  classical
  by_cases hit : Mark extra x
  · rw [show cost extra x=x from Row314CostlyTerminalLift.at_discount hit]
    exact ⟨le_rfl,Nat.le_mul_of_pos_left _ (by positivity)⟩
  let stock:=Row314TwoFamilyIndependentFootprints.weight ThreeRow224Closed.scale
  have retain : cost extra x=Row314CostedPointed.K*stock x := Row314CostlyTerminalLift.at_retained hit
  have addr : x=parent (2*(x/576)) := by unfold parent;omega
  have live : ThreeRow224Price.Live x := by
    rw [addr];exact Row314OwnOneTwinVariableClock.own1_live (by omega)
  have eq : stock x=fee x*x := ThreeRow314Price.at_open314 live (by omega)
  have cap : fee x≤2^807 := (tariff.bounded x).trans
    (by decide +kernel : Row314TariffBottom.ceiling Row314FootRank.high≤2^807)
  have kpos : 0<Row314CostedPointed.K := Nat.succ_pos _
  have kcap : Row314CostedPointed.K≤2^330 := by decide +kernel
  have both : Row314CostedPointed.K*fee x≤2^1137 :=
    (Nat.mul_le_mul kcap cap).trans (by decide +kernel)
  rw [retain,eq,←Nat.mul_assoc]
  exact ⟨Nat.le_mul_of_pos_left _ (Nat.mul_pos kpos (positive _)),Nat.mul_le_mul_right _ both⟩

theorem cofinal (extra : ℕ→Prop) {s : Seed} (v : Valid s) (floor : ℕ) :
    ∃ t, floor≤t ∧ e s t%2^(s.atDepth+1)=2^s.atDepth ∧
      ∀ h, parent h=b s t → Row314PaidCrossed.PaidCrossed (cost extra) h := by
  obtain ⟨t,u,tg,_,lock,fit,lo,hi⟩:=HeavyLockSeedGeometry.purchase v floor
  refine ⟨t,tg,lock,?_⟩
  intro h hb
  have c : b s u%576=82 := by unfold b;omega
  have a : b s t%576=82 := by unfold b;omega
  have funds := ((row_bounds extra c).2.trans_lt fit).trans_le (row_bounds extra a).1
  apply Or.inl; apply Or.inr; apply Or.inr; apply Or.inl
  refine ⟨b s u,by unfold b;omega,by omega,by simpa only [hb] using funds,
    ⟨s.leftClock,s.leftClock+2000,?_⟩,⟨s.rightClock,s.rightClock+2000,?_⟩⟩
  · simpa only [hb] using lo
  · simpa only [hb] using hi

theorem original {s : Seed} (v : Valid s) (floor : ℕ) :
    ∃ t, floor≤t ∧ e s t%2^(s.atDepth+1)=2^s.atDepth ∧
      ∀ h, parent h=b s t → Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h :=
  cofinal _ v floor

#print axioms row_bounds
#print axioms original
end CollatzConjecture.HeavyLockDeepSeedRank
