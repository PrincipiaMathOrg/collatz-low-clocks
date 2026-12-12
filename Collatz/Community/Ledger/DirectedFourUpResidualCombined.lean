import Collatz.Community.Ledger.DirectedFourAddressGates
import Collatz.Community.Ledger.DirectedFourGadgetCover

/-! # Directed gap four: both upward covers removed at once

The address certificates of `DirectedFourAddressGates` (452 classes of the
profile index mod powers of 3, 56% of `k mod 3^7`) and the unbounded gadget
family of `DirectedFourGadgetCover` both pay the upward comparison
`P b → P (9b-1)` from the directed rule alone. Only parents outside both covers
remain in the upward residual. -/

namespace CollatzConjecture.DirectedFourUpResidualCombined

open DirectedFourTowerGap (Forward)

/-- The upward callbacks left after the address certificates and every gadget
class are removed. -/
def UpResidualBoth (P : ℕ → Prop) : Prop :=
  ∀ b, 0 < b → TriplingMersenneSupport.S b → TriplingFullHorizonResidual.Residual4 b →
    b%2187 ≠ 820 → ¬ DirectedFourAddressGates.Certified DirectedFourAddressGates.certs b →
    ¬ DirectedFourGadgetCover.Covered b →
    TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P b → P b → P (9*b-1)

theorem collatz_iff_directed_up_both :
    (∀ n, 0 < n → ReachesOne n) ↔ Forward ReachesOne ∧ UpResidualBoth ReachesOne := by
  constructor
  · intro h
    exact ⟨fun u _ _ => h _ (by omega), fun b _ _ _ _ _ _ _ _ => h _ (by omega)⟩
  · rintro ⟨fwd, up⟩
    refine DirectedFourAddressGates.collatz_iff_directed_up_certified.mpr ⟨fwd, ?_⟩
    intro b pb sp r4 addr cert below pbb
    by_cases cov : DirectedFourGadgetCover.Covered b
    · exact DirectedFourGadgetCover.up_of_covered
        OneFamilyChainEndToEnd.reachesOne_shortcut_invariant fwd cov pbb
    · exact up b pb sp r4 addr cert cov below pbb

end CollatzConjecture.DirectedFourUpResidualCombined

#print axioms CollatzConjecture.DirectedFourUpResidualCombined.collatz_iff_directed_up_both
