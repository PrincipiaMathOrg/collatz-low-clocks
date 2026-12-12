import Collatz.Community.Ledger.HeavyLockSingleFloorBook
namespace CollatzConjecture.HeavyLockOneFloorFilter
open HeavyLockCommonFloorAPI HeavyLockCommonFloorBook
open Row314CommonRank (parent Below)
open ThreeLowPairRank (Q)
def onRow (r : Record) (b : ℕ) := decide
  (b%576=82 ∧ qs r ≤ b/576 ∧ qd r ∣ b/576-qs r)
def covered (b : ℕ) := rows.any (fun r=>onRow r b)
theorem covered_iff (b : ℕ) : covered b=true ↔ ∃ r∈rows, ∃ z, b=82+576*q r z := by
  constructor
  · intro hit
    obtain ⟨r,m,yes⟩:=List.any_eq_true.mp hit
    obtain ⟨addr,low,z,h⟩:=of_decide_eq_true yes
    refine ⟨r,m,z,?_⟩
    have bz : b/576=qs r+qd r*z := by omega
    unfold q;omega
  · rintro ⟨r,m,z,rfl⟩
    apply List.any_eq_true.mpr
    refine ⟨r,m,decide_eq_true ?_⟩
    have h : (82+576*q r z)/576=q r z := by omega
    rw [h];unfold q
    exact ⟨by omega,by omega,⟨z,by omega⟩⟩
theorem paid {b : ℕ} (hit : covered b=true) {h : ℕ} (src : parent h=b) :
    Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h := by
  obtain ⟨r,m,z,eq⟩:=(covered_iff b).mp hit
  obtain ⟨_,_,_,_,pay⟩:=HeavyLockCommonFloorWallet.original m z
  exact pay h (src.trans eq)
theorem outside {h : ℕ} (unpaid : ¬Row314PaidCrossed.PaidCrossed Row314CrossedFloorBatchCriterion.weight h) :
    covered (parent h)=false := by
  cases hit : covered (parent h)
  · rfl
  exact False.elim (unpaid (paid hit rfl))
#print axioms outside
end CollatzConjecture.HeavyLockOneFloorFilter
