import Collatz.Community.Ledger.WalletMixedOwnerReceipts
import Collatz.Community.Ledger.WalletLastPivotRank
import Collatz.Community.Ledger.OriginalMarkedOwner
set_option maxRecDepth 60000
namespace CollatzConjecture.WalletMixedOwnerTariff
open WalletMixedOwnerReceipts (Case cases)
open Row314CommonRank (parent Guard Paid)
open Row314BatchRetainedShield (stock)
open OriginalPhysicalComponents (rep)
private abbrev OrbitJoin := OriginalPhysicalComponents.Joined
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314TwoFamilyIndependentPointed (Keep fee)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion

theorem unit {d : ℕ} (five : d%2304=2098) (nr : d%9437184≠6010930)
    (addr : d%301989888=571723570%301989888) : stock d=d :=by
  let a:=571723570%301989888
  have ready : RayPackedStock.Ready a 301989888 :=RayPackedStock.interior
    .b41472_37042Path 0 (by decide +kernel) _ _ (by decide +kernel) (by decide +kernel)
  have e : d=a+301989888*(d/301989888) :=by have z:=Nat.mod_add_div d 301989888;dsimp [a];omega
  have fl :=(ready (d/301989888)).1
  rw [←e] at fl
  exact WalletLastPivotRank.stock_floor five (by unfold Row314OwnThreeFourFive.Raised;omega) fl

private theorem label {x y : ℕ} (j : OrbitJoin x y) : ReachesOne x ↔ ReachesOne y :=by
  rw [←OriginalPhysicalComponents.basin,←OriginalPhysicalComponents.basin,OriginalPhysicalComponents.rep_iff.mpr j]
private theorem same {x y : ℕ} (l : ReachesOne x) (r : ReachesOne y) : Row314SmallerTransfers.Meets x y :=by
  obtain ⟨i,a⟩:=(reachesOne_iff_shortcut x).mp l
  obtain ⟨j,b⟩:=(reachesOne_iff_shortcut y).mp r
  exact ⟨i,j,a.trans b.symm⟩

/-- A failure of these original ordinary/crossed affordable transfers
forces a positive failing input strictly below this particular terminal. -/
theorem below_gate {e : Case} (mem : e∈cases) (t h : ℕ) (addr : parent h=e.owner.eval t)
    (gd : Guard h) (miss : ¬Row314PaidCrossed.PaidCrossed stock h) :
    ∃ n,0<n ∧ n<e.gate.eval t ∧ ¬ReachesOne n :=by
  classical
  by_contra! all
  obtain ⟨dp,sm,five,nr,res,l,u,lp,lt,up,ut,lo,ports⟩:=WalletMixedOwnerReceipts.facts mem t
  have own := (label lo).mpr (all l lp lt)
  have fit : stock (e.donor.eval t)<stock (parent h) :=by
    rw [unit five nr res]
    exact (lt_of_lt_of_eq sm addr.symm).trans_le (OriginalMarkedOwner.physical gd)
  have one : (e.donor.eval t)%9=1 :=by omega
  apply miss
  cases cross : e.crossed
  · simp only [cross,Bool.false_eq_true,if_false] at ports
    refine Or.inl (Or.inr (Or.inr (Or.inl ⟨e.donor.eval t,dp,one,fit,?_,?_⟩)))
    · rw [addr];exact same own ((label ports.2).mpr (all u up ut))
    · rw [addr];exact ports.1
  · simp only [cross,if_true] at ports
    refine Or.inr ⟨e.donor.eval t,dp,one,fit,?_,?_⟩
    · rw [addr];exact same own ((label ports.2).mpr (all u up ut))
    · rw [addr];exact ports.1

theorem native {e : Case} (mem : e∈cases) (t h : ℕ) (addr : parent h=e.owner.eval t)
    (gd : Guard h) (remaining : Row314CostedPointed.Residual Row314FootRank.high fee Shield Keep Extra h) :
    ∃ n,0<n ∧ n<e.gate.eval t ∧ ¬ReachesOne n :=by
  apply below_gate mem t h addr gd
  rintro (paid|cross)
  · exact remaining.2.2.2.1 paid
  · exact remaining.2.2.2.2 (Or.inr (Or.inr cross))
#print axioms unit
#print axioms below_gate
#print axioms native
end CollatzConjecture.WalletMixedOwnerTariff
