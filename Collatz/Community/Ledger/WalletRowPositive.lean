import Collatz.Community.Ledger.WalletRowRaw
import Collatz.Community.Ledger.WalletTwoPlaceExamples
namespace CollatzConjecture.WalletRowPositive
open WalletWholeCalledExit (Y O)
open WalletCalledSisterCore (L M Z F)
open WalletTwoPlaceExamples (walk walk_eq)
open Row314SmallerTransfers (Meets)
local notation "T" =>shortcutStep
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

def Receipt (v : ℕ) := Row314FootRank.Foot (F v) ∧ Meets (L v) (M v) ∧ Meets (Y v) (Z v)
theorem joins68 : Receipt WalletRowWindow.v68 :=by
  refine ⟨WalletTwoPlaceDonor.genuine (v:=WalletRowWindow.v68) ?_,⟨348,348,?_⟩,⟨63,63,?_⟩⟩
  · unfold WalletTwoPlaceDonor.Active;decide +kernel
  · rw [←walk_eq,←walk_eq];decide +kernel
  · rw [←walk_eq,←walk_eq];decide +kernel
theorem joins112 : Receipt WalletRowWindow.v112 :=by
  refine ⟨WalletTwoPlaceDonor.genuine (v:=WalletRowWindow.v112) ?_,⟨368,582,?_⟩,⟨766,533,?_⟩⟩
  · unfold WalletTwoPlaceDonor.Active;decide +kernel
  · rw [←walk_eq,←walk_eq];decide +kernel
  · rw [←walk_eq,←walk_eq];decide +kernel
theorem joins182 : Receipt WalletRowWindow.v182 :=by
  refine ⟨WalletTwoPlaceDonor.genuine (v:=WalletRowWindow.v182) ?_,⟨661,680,?_⟩,⟨50,50,?_⟩⟩
  · unfold WalletTwoPlaceDonor.Active;decide +kernel
  · rw [←walk_eq,←walk_eq];decide +kernel
  · rw [←walk_eq,←walk_eq];decide +kernel
theorem joins196 : Receipt WalletRowWindow.v196 :=by
  refine ⟨WalletTwoPlaceDonor.genuine (v:=WalletRowWindow.v196) ?_,⟨455,455,?_⟩,⟨553,653,?_⟩⟩
  · unfold WalletTwoPlaceDonor.Active;decide +kernel
  · rw [←walk_eq,←walk_eq];decide +kernel
  · rw [←walk_eq,←walk_eq];decide +kernel
theorem joins272 : Receipt WalletRowWindow.v272 :=by
  refine ⟨WalletTwoPlaceDonor.genuine (v:=WalletRowWindow.v272) ?_,⟨605,567,?_⟩,⟨50,50,?_⟩⟩
  · unfold WalletTwoPlaceDonor.Active;decide +kernel
  · rw [←walk_eq,←walk_eq];decide +kernel
  · rw [←walk_eq,←walk_eq];decide +kernel
theorem joins368 : Receipt WalletRowWindow.v368 :=by
  refine ⟨WalletTwoPlaceDonor.genuine (v:=WalletRowWindow.v368) ?_,⟨652,625,?_⟩,⟨142,142,?_⟩⟩
  · unfold WalletTwoPlaceDonor.Active;decide +kernel
  · rw [←walk_eq,←walk_eq];decide +kernel
  · rw [←walk_eq,←walk_eq];decide +kernel
theorem joins496 : Receipt WalletRowWindow.v496 :=by
  refine ⟨WalletTwoPlaceDonor.genuine (v:=WalletRowWindow.v496) ?_,⟨80,80,?_⟩,⟨591,591,?_⟩⟩
  · unfold WalletTwoPlaceDonor.Active;decide +kernel
  · rw [←walk_eq,←walk_eq];decide +kernel
  · rw [←walk_eq,←walk_eq];decide +kernel
#print axioms joins496
end CollatzConjecture.WalletRowPositive
