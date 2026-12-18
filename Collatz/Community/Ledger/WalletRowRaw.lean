import Collatz.Community.Ledger.WalletRowWindow
import Collatz.Community.Ledger.WalletBoundedPaid
namespace CollatzConjecture.WalletRowRaw
open WalletWholeCalledExit (O B)
open WalletRowWindow (banned window window_sound)
open Row314CommonRank (parent)
local notation "T" =>shortcutStep
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

theorem bounded {W : ℕ→ℕ} {v h H : ℕ} (address : parent h=O v) (start : 26≤H)
    (check : window (banned v) H (9*O v) H (9*O v-1)=true)
    (physical : ∀ c,c≤W c) (rates : ∀ c,21*c≤W c ∨ c%576=370) (owner : W (O v)=O v)
    (expensive : ∃ c,ThreeRow224Price.Live c ∧ c%288=82 ∧ c<O v ∧ W (O v)≤W c) :
    ¬WalletBoundedPaid.Bounded W h H :=by
  apply WalletBoundedPaid.excluded address start _ _ expensive
  · intro i hi n p j hj
    have nn : banned v n=true :=by unfold banned;rw [decide_eq_true_eq];exact .inl p
    exact window_sound check nn (by unfold O;unfold B at p;omega) i hi j hj
  · intro c cp money i hi j hj
    obtain ⟨sm,sml⟩:=WalletSingleDonorRow.cheap physical rates owner money
    have no : banned v (9*c-1)=true :=by unfold banned;rw [decide_eq_true_eq];rcases sml with q|q <;> omega
    exact window_sound check no (by omega) i hi j hj
theorem raw68 : window (banned WalletRowWindow.v68) 32 (9*O WalletRowWindow.v68) 32 (9*O WalletRowWindow.v68-1)=true :=by decide +kernel
theorem raw112 : window (banned WalletRowWindow.v112) 32 (9*O WalletRowWindow.v112) 32 (9*O WalletRowWindow.v112-1)=true :=by decide +kernel
theorem raw182 : window (banned WalletRowWindow.v182) 32 (9*O WalletRowWindow.v182) 32 (9*O WalletRowWindow.v182-1)=true :=by decide +kernel
theorem raw196 : window (banned WalletRowWindow.v196) 32 (9*O WalletRowWindow.v196) 32 (9*O WalletRowWindow.v196-1)=true :=by decide +kernel
theorem raw272 : window (banned WalletRowWindow.v272) 32 (9*O WalletRowWindow.v272) 32 (9*O WalletRowWindow.v272-1)=true :=by decide +kernel
theorem raw368 : window (banned WalletRowWindow.v368) 32 (9*O WalletRowWindow.v368) 32 (9*O WalletRowWindow.v368-1)=true :=by decide +kernel
theorem raw496 : window (banned WalletRowWindow.v496) 32 (9*O WalletRowWindow.v496) 32 (9*O WalletRowWindow.v496-1)=true :=by decide +kernel
#print axioms bounded
#print axioms raw496
end CollatzConjecture.WalletRowRaw
