import Mathlib
import Collatz.Community.Ledger.TowerCallbackInS

/-!
# One evaluated pair-chain word certifies StepOnS on a whole class (API)

`callback_class`: let `δ ≥ 21` and let `cert : run b (r, 3^δ r + (3^δ - 1), δ, 3^δ - 1)` reach
`(0,0)` (one `decide +kernel`). Then every (2;1,4) parent `B = 10 + 144k`, `17 + 243k = 2^h w`,
of height `h ≥ 82` (`δ ≤ h + 1`) with `3^(h+2-δ) w - 1 ≡ r (mod 2^b)` and small cofactor
`2^(h-2+size w) ≤ 3^(h-2)` is in `S` and satisfies `OriginalWalletGraph.Callback B`, the
`B`-instance of `OneFamilyChainEndToEnd.StepOnS`.
-/

namespace CollatzConjecture.TowerCallbackClass


open CollatzConjecture.TowerPairChain

theorem callback_class {b r δ h w k : ℕ} (hδ : 21 ≤ δ) (hδh : δ ≤ h + 1) (hh : 82 ≤ h) (hw : 0 < w)
    (hv : 2 ^ h * w = 17 + 243 * k)
    (hr : (3 ^ (h + 2 - δ) * w - 1) % 2 ^ b = r)
    (cert : (run b (r, 3 ^ δ * r + (3 ^ δ - 1), δ, (3 : ℤ) ^ δ - 1)).2.2 = (0, 0))
    (small : 2 ^ (h - 2 + Nat.size w) ≤ 3 ^ (h - 2)) :
    TriplingMersenneSupport.S (10 + 144 * k) ∧ OriginalWalletGraph.Callback (10 + 144 * k) := by
  have hS := TowerCallbackInS.in_S_small (by omega) hw hv small
  refine ⟨hS, TowerCallback.callback_sibling hh hw hv (a := h + 2 - δ) (δ := δ) (b := b)
    (by omega) hδ (by omega) ?_ hS⟩
  exact TowerPairStep21.absorbed_class_sibling hw (by omega) hr cert

end CollatzConjecture.TowerCallbackClass
