import Collatz.Community.Ledger.Row314SignedFloorBuyer
import Collatz.Community.Ledger.Row314Raw53Original6696
import Collatz.Community.Ledger.Row314RegisteredCarryCharts

namespace CollatzConjecture.Row314Raw53SixthTrit377
open Row314DirectAffineCoupons (stock)
open Row314Shared54Coupons (priced)
open Row314RegisteredCarryCharts (buyer)
open Row314Raw53NativePhases (raw)
open Row314Raw53Original6696 (Guard guards signedBuyer same_buyer)
set_option maxRecDepth 50000
set_option maxHeartbeats 1200000

theorem wallet (j : ℕ) : stock (343679980504068428338 + 664082786653543858176*j) =
    343679980504068428338 + 664082786653543858176*j := by
  apply priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_12772, .b41472_12772Path,
    Row314JointInterior.b41472_12772[0]'(by decide +kernel),
    List.getElem_mem (by decide +kernel), ?_⟩
  change (343679980504068428338 + 664082786653543858176*j) % 1207959552 =
    1579979314 % 1207959552
  omega

/-- A single fee-one Interior supplies both literal clock-24 rails on this whole
six-trit progression, at the actual caller's price. -/
theorem raw_original (j : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (377+729*j))) :
    ThreeLowPairRank.Q P (buyer (377+729*j)) :=
  Row314SignedFloorBuyer.original 377 729 (343679980504068428338,664082786653543858176)
    66 false .zero wallet (by decide +kernel) j True.intro inv below

theorem original (g : Guard) (hg : g ∈ guards) (i : ℕ) (cell : raw g.nativeRow i % 729 = 377)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer g i)) :
    ThreeLowPairRank.Q P (signedBuyer g i) := by
  rw [same_buyer _ hg] at below ⊢
  have addr : raw g.nativeRow i = 377+729*(raw g.nativeRow i / 729) := by omega
  rw [addr] at below ⊢
  exact raw_original _ inv below

#print axioms raw_original
#print axioms original
end CollatzConjecture.Row314Raw53SixthTrit377
