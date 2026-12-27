import Mathlib
import Collatz.Community.Ledger.TowerLowerArm
import Collatz.Community.Ledger.OneFamilyStepBridge
import Collatz.Community.Ledger.OriginalWalletGraph

/-!
# The literal callback (StepOnS instance) on absorbed classes of a cashed sibling, h ≥ 82

`OriginalWalletGraph.Callback B` is the `B`-instance of `OneFamilyChainEndToEnd.StepOnS`: every
shortcut-invariant `P` satisfying the rank-`V` Below hypothesis at `B` has `Q P B`. At a sparse
parent the Below pays every label `x` with `196609 x ≤ B` (`OneFamilyStepBridge.labels_of_sparse_below`).
Both arms of a (2;1,4) parent `B = 10 + 144k` of height `h ≥ 82` are paid when the pair chain
from `(δ, 3^δ - 1)` (`δ ≥ 21`) is absorbed: the lower arm by `TowerLowerArm.lower_cash82`, the
upper arm through the sibling `2^a w - 1` (`TowerPairStep.sibling_cash`, `upper_meets`).
So `callback_sibling`: for such `B` in `S`, `Callback B` holds. `callback21`: the explicit
δ = 21 class of n-375b7a9257.
-/

namespace CollatzConjecture.TowerCallback

open CollatzConjecture.TowerPairChain

theorem callback_sibling {h w k a δ b : ℕ} (hh : 82 ≤ h) (hw : 0 < w)
    (hv : 2 ^ h * w = 17 + 243 * k) (ha : 1 ≤ a) (hδ : 21 ≤ δ) (hE : a + δ = h + 2)
    (habs : (run b (3 ^ a * w - 1, 3 ^ (h + 2) * w - 1, δ, (3 : ℤ) ^ δ - 1)).2.2 = (0, 0))
    (hS : TriplingMersenneSupport.S (10 + 144 * k)) :
    OriginalWalletGraph.Callback (10 + 144 * k) := by
  intro P hp below
  have low := TowerLowerArm.lower_cash82 hh hw hv
  have cash := TowerPairStep.sibling_cash hw hv hδ hE
  have meet := TowerPairStep.upper_meets hw hv ha (by omega) hE habs
  have hU : 0 < 2 ^ a * w - 1 := by
    have : 2 ≤ 2 ^ a * w := by
      have : 2 ≤ 2 ^ a := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
      exact le_trans this (Nat.le_mul_of_pos_right _ hw)
    omega
  have p1 : P (10 + 144 * k) ↔ P 1 :=
    (UnequalClockAgreement.iter_iff hp (h + 4) _).trans
      (OneFamilyStepBridge.labels_of_sparse_below hp hS below
        (UnequalClockAgreement.iter_pos _ (by omega)) low)
  have p2 : P (2 ^ a * w - 1) ↔ P 1 :=
    OneFamilyStepBridge.labels_of_sparse_below hp hS below hU cash
  have e9 : 9 * (10 + 144 * k) - 1 = 89 + 1296 * k := by omega
  have p3 : P (89 + 1296 * k) ↔ P (2 ^ a * w - 1) := by
    rw [UnequalClockAgreement.iter_iff hp (2 + (h + 2) + b) (89 + 1296 * k), meet]
    exact (UnequalClockAgreement.iter_iff hp (a + b) _).symm
  show P (10 + 144 * k) ↔ P (9 * (10 + 144 * k) - 1)
  rw [e9]
  exact p1.trans (p3.trans p2).symm

/-- **StepOnS on the explicit δ = 21 family at every height `h ≥ 82`.** -/
theorem callback21 {h w k : ℕ} (hh : 82 ≤ h) (hw : 0 < w) (hv : 2 ^ h * w = 17 + 243 * k)
    (hr : (3 ^ (h - 19) * w - 1) % 2 ^ 50 = 491007206725626)
    (hS : TriplingMersenneSupport.S (10 + 144 * k)) :
    OriginalWalletGraph.Callback (10 + 144 * k) :=
  callback_sibling hh hw hv (by omega) (le_refl 21) (by omega)
    (TowerPairStep21.absorbed_class_sibling (δ := 21) hw (by omega) hr TowerPairStep21.cert21) hS

end CollatzConjecture.TowerCallback
