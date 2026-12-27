import Collatz.Community.Ledger.Row314B08SixArms

namespace CollatzConjecture.Row314B08SixArms
open Axis36OddGate (Agree N)
open Axis36ReturnPrice (buyer)
open Row314B08GateFourInterior (BuyerExclusion)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
set_option autoImplicit false

theorem lower98 (k : ℕ) : shortcutStep^[7] (N (98+128*k)) =
    24166767602+31381059609*k := by
  rw [show N (98+128*k) = 114568379741+2^7*(1162261467*k) by unfold N; omega,
      shortcutIterate_add_pow,
      show shortcutStep^[7] 114568379741 = 24166767602 by decide +kernel,
      show shortcutSlope 7 114568379741 = 27 by decide +kernel]
  omega

theorem upper98 (k : ℕ) : shortcutStep^[7] (Y2 (98+128*k)) =
    24166767602+31381059609*k := by
  rw [show Y2 (98+128*k) = 1031115417664+2^7*(10460353203*k) by unfold Y2 N; omega,
      shortcutIterate_add_pow,
      show shortcutStep^[7] 1031115417664 = 24166767602 by decide +kernel,
      show shortcutSlope 7 1031115417664 = 3 by decide +kernel]
  omega

theorem original98 (excluded : BuyerExclusion) (k : ℕ) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (buyer (98+128*k))) : Agree P (buyer (98+128*k)) :=
  original excluded _ (Or.inl ⟨7,7,(lower98 k).trans (upper98 k).symm⟩) inv below

#print axioms lower98
#print axioms upper98
#print axioms original98
end CollatzConjecture.Row314B08SixArms
