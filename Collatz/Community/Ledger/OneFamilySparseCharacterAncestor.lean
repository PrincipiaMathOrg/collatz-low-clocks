import Collatz.Community.Ledger.OneFamilySparseCharacterWindowUnion
import Collatz.Community.Ledger.OneFamilySparseCharacterConnectorGuard
import Collatz.Community.Ledger.OneFamilySparseCharacterWindow0
import Collatz.Community.Ledger.OneFamilySparseCharacterWindow1
import Collatz.Community.Ledger.OneFamilySparseCharacterWindow2
import Collatz.Community.Ledger.OneFamilySparseCharacterWindow3
import Collatz.Community.Ledger.OneFamilySparseCharacterWindow4
import Collatz.Community.Ledger.OneFamilySparseCharacterWindow5

namespace CollatzConjecture.OneFamilySparseCharacterAncestor
open OneFamilySparseCharacterWindow OneFamilySparseCharacterWindow0 OneFamilySparseCharacterWindow1 OneFamilySparseCharacterWindow2 OneFamilySparseCharacterWindow3 OneFamilySparseCharacterWindow4 OneFamilySparseCharacterWindow5 OneFamilySparseCharacterConnectorGuard
open OneFamilySparseCharacterConnector (buyer)
open OneFamilyResidual (StepOn)
open TriplingMersenneSupport (S paperRequests)
open TriplingFullHorizonResidual (Residual4)
set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

private theorem excludes (f g : Bool) (imp:f=true → g=true) (no:g=false) : f=false := by
  cases h : f with
  | false => rfl
  | true => exact Bool.noConfusion ((imp h).symm.trans no)

private theorem window_of {yy hh : ℕ} (hw : yy≤B/196609) (tm : hh≤203)
    (reach : shortcutStep^[hh] yy=9*B-1) : (List.range 204).any eligible=true :=
  OneFamilySparseAffordableWindow.scan_of_hit (A:=B/196609) (H:=203) (U:=9*B-1)
    (by decide) ⟨hh,tm,yy,hw,reach⟩

private theorem route (hit : TriplingShortAncestorResidual.search B 203 (9*B-1)=true) :
    (List.range 204).any eligible=true := by
  obtain ⟨y,j,_,pay,jH,reach⟩ := (TriplingShortAncestorResidual.search_iff B 203 (9*B-1)).mp hit
  exact window_of ((Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.mul_comm] using pay)) jH reach

theorem no_ancestor : TriplingShortAncestorResidual.search B 203 (9*B-1)=false :=
    excludes _ _ route OneFamilySparseCharacterWindowUnion.excluded

end CollatzConjecture.OneFamilySparseCharacterAncestor
