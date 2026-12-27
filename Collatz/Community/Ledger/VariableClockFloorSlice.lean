import Collatz.Community.Ledger.WalletBottomFork

/-! # The first variable-clock slice of tiles (2,15) and (2,5)

On the even trap level `j = 2` the helper `c = w` (with `w = X - 1` at the
tile's fixed clock) lies on the `244 mod 288` floor for one class of `t` mod 32.
Its two arms join the buyer's two arms after three steps, so the buyer's
Height-1 comparison follows from the agreement below.
This settles `t ≡ 19 (mod 32)` of tile (2,15) and `t ≡ 31 (mod 32)` of tile (2,5).
It does not close either tile.
-/
namespace CollatzConjecture.VariableClockFloorSlice
open WalletBottomFork
open WalletFiveEqualRank (Q)
open ThreeHeightSixGateCertificates (Form value upper endpoint)

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

variable {W : ℕ → ℕ} {P : ℕ → Prop}
variable (price : Face W) (inv : ∀ n, P n ↔ P (shortcutStep n))

include price inv in
/-- Tile (2,15), `t = 19 + 32 m`: `B = 6582034 + 18874368 t`. -/
theorem tile_2_15_slice : Line W P 365195026 603979776 := by
  intro z below
  change TriplingAgreementBelowWith W P (value ⟨365195026,603979776⟩ z) at below
  change Q P (value ⟨365195026,603979776⟩ z)
  have base : Joins ⟨365195026,603979776⟩ 24 ⟨3856016,6377292⟩ ⟨104112418,172186884⟩ := by
    decide +kernel
  obtain ⟨lo,hi⟩ := labels inv base z
  have bb : OnFloor ⟨365195026,603979776⟩ := by decide
  have r := link price inv bb below ⟨10282708,17006112⟩ 3 ⟨3856016,6377292⟩
    ⟨104112418,172186884⟩ (by decide) (by decide +kernel)
  exact lo.trans (r.trans hi.symm)

include price inv in
/-- Tile (2,5), `t = 31 + 32 m`: `B = 11026 + 18432 t`. -/
theorem tile_2_5_slice : Line W P 582418 589824 := by
  intro z below
  change TriplingAgreementBelowWith W P (value ⟨582418,589824⟩ z) at below
  change Q P (value ⟨582418,589824⟩ z)
  have base : Joins ⟨582418,589824⟩ 14 ⟨77744,78732⟩ ⟨2099074,2125764⟩ := by
    decide +kernel
  obtain ⟨lo,hi⟩ := labels inv base z
  have bb : OnFloor ⟨582418,589824⟩ := by decide
  have r := link price inv bb below ⟨207316,209952⟩ 3 ⟨77744,78732⟩
    ⟨2099074,2125764⟩ (by decide) (by decide +kernel)
  exact lo.trans (r.trans hi.symm)

/-- The same slices for the project's rank `V J`. -/
theorem tile_2_15_slice_V (J : ℕ → ℕ) {R : ℕ → Prop} (hp : ∀ n, R n ↔ R (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) R 365195026 603979776 :=
  tile_2_15_slice (face J) hp

theorem tile_2_5_slice_V (J : ℕ → ℕ) {R : ℕ → Prop} (hp : ∀ n, R n ↔ R (shortcutStep n)) :
    Line (WalletUnifiedResidual.V J) R 582418 589824 :=
  tile_2_5_slice (face J) hp

#print axioms tile_2_15_slice
#print axioms tile_2_5_slice
#print axioms tile_2_15_slice_V
#print axioms tile_2_5_slice_V
end CollatzConjecture.VariableClockFloorSlice
