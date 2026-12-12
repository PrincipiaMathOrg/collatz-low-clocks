import Collatz.Community.Ledger.ThreeSeedTower314
import Collatz.Community.Ledger.ThreeSeedTowerPair224to303
import Collatz.Community.Ledger.ThreeOriginalPrices
import Mathlib.Tactic

/-!
# Seed-tower callbacks at the original Three rank

The callback forms of `ThreeSeedTower314.seed314` and `ThreeSeedTowerPair224to303.pair224to303`
at `TriplingNineStackedThree.rank` (the original prices of `ThreeOriginalPrices`): `Below(x)`
buys `Q B` for the cheaper bottom parent `B` (`rank B = B < x = rank x`), hence `Q x`.
-/

namespace CollatzConjecture.ThreeSeedTowerCallbacks

open CollatzConjecture.ThreeSeedTowerCore CollatzConjecture.ThreeSeedTower314
  CollatzConjecture.ThreeSeedTowerPair224to303

set_option maxHeartbeats 1000000 in
/-- The callback form at the original Three rank (`TriplingNineStackedThree.rank`): `Below(x)`
buys `Q B` for the cheaper bottom parent `B`, hence `Q x`. -/
theorem callback314 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (g w x : ℕ) (hrow : (278 + 4 ^ (g + 11) * w) % 27 = 3)
    (h32 : 3 ^ (g + 8) * w % 32 = 19) (hx : 3 * x = 278 + 4 ^ (g + 11) * w)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P x) :
    P x ↔ P (9 * x - 1) := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = 1 + 3 ^ (g + 8) * w := ⟨_, rfl⟩
  obtain ⟨hxr, hBr, hBpos, hBx, -, -, -, -, -, -, hQ⟩ := seed314 hp g w x B hrow h32 hx hBdef
  have hB9 : B % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd B (show 9 ∣ 288 by norm_num), hBr]
  apply hQ.mpr
  apply below B hBpos hB9
  rw [ThreeOriginalPrices.rank_bottom B (Or.inl hBr),
    ThreeOriginalPrices.rank_bottom x (Or.inr (Or.inr hxr))]
  exact hBx

set_option maxHeartbeats 1000000 in
/-- Callback form at `TriplingNineStackedThree.rank`: `Below(x)` buys `Q B` for the cheaper
row-303 parent `B`, hence `Q x`. -/
theorem callback224to303 {P : ℕ → Prop} (hp : ∀ m, P m ↔ P (shortcutStep m))
    (g u x : ℕ) (hrow : (1972 + 2 ^ (2 * g + 65) * u) % 81 = 9)
    (hx : 9 * x = 1972 + 2 ^ (2 * g + 65) * u)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P x) :
    P x ↔ P (9 * x - 1) := by
  obtain ⟨B, hBdef⟩ : ∃ B, B = 11467 + 2 ^ (2 * g + 55) * (9 * u) := ⟨_, rfl⟩
  obtain ⟨hxr, hBr, hBpos, hBx, -, -, -, -, hQ⟩ := pair224to303 hp g u x B hrow hx hBdef
  have hB9 : B % 9 = 1 := by
    rw [← Nat.mod_mod_of_dvd B (show 9 ∣ 144 by norm_num), hBr]
  apply hQ.mpr
  apply below B hBpos hB9
  rw [ThreeOriginalPrices.rank_bottom B (Or.inr (Or.inl hBr)),
    ThreeOriginalPrices.rank_bottom x (Or.inl hxr)]
  exact hBx

#print axioms callback314
#print axioms callback224to303

end CollatzConjecture.ThreeSeedTowerCallbacks
