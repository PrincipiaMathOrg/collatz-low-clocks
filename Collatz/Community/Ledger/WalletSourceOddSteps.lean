import Collatz.Community.Ledger.WalletOfficialSourceWindows
import Collatz.Community.Ledger.WalletOfficialProgressions
namespace CollatzConjecture.WalletSourceOddSteps
open Row314ResidualBuyerRank (Source Live)
open Row314CommonRank (parent)
open Finset
noncomputable def samples (E : ℕ→Prop) (a d A Y : ℕ) : Finset ℕ :=by
  classical exact (Ioc A (A+Y)).filter (fun t=>E (a+d*t))

theorem physical (a A Y : ℕ) {H u : ℕ} (hp : 0<H) (odd : Odd u) :
    (samples Live a (H*u) A Y).card^20≤WalletOfficialProgressions.coefficient H*Y^19 :=by
  classical
  have sub : samples Live a (H*u) A Y⊆WalletOriginalLocalSaving.row a (H*u) A Y :=by
    intro t mem;obtain ⟨ok,h⟩:=mem_filter.mp mem
    exact mem_filter.mpr ⟨ok,WalletOfficialSourceWindows.fails h⟩
  exact (Nat.pow_le_pow_left (card_le_card sub) _).trans (WalletOfficialProgressions.any_stride _ _ _ hp odd)

theorem source (a A Y : ℕ) {H u : ℕ} (hp : 0<H) (odd : Odd u) :
    (samples Source a (H*u) A Y).card^20≤WalletOfficialProgressions.coefficient (32*H)*Y^19 :=by
  classical
  have sub : samples Source a (H*u) A Y⊆samples Live (parent a) ((32*H)*(9*u)) A Y :=by
    intro t mem;obtain ⟨ok,h⟩:=mem_filter.mp mem
    apply mem_filter.mpr
    refine ⟨ok,a+H*u*t,?_,h⟩
    unfold parent;ring
  exact (Nat.pow_le_pow_left (card_le_card sub) _).trans
    (physical _ _ _ (Nat.mul_pos (by decide) hp) ((by decide : Odd (9:ℕ)).mul odd))

theorem all_odd (a d A Y : ℕ) (odd : Odd d) :
    (samples Source a d A Y).card^20≤WalletOfficialProgressions.coefficient 32*Y^19 :=by
  simpa using source a A Y (H:=1) (by decide) odd

#print axioms physical
#print axioms source
#print axioms all_odd
end CollatzConjecture.WalletSourceOddSteps
