import Mathlib
import Collatz.Community.Ledger.MergerBridge

namespace CleanMergerBridge

/-- Clean-merger bridge: common reach `y < B` plus any clean-segment /
Below-`W` purchase hypotheses (carried abstractly as `Clean`, since the
equivalence needs only common reach and invariance) gives
`P B ↔ P (9*B - 1)`. -/
theorem bridge_of_clean_merger {P : ℕ → Prop} {T : ℕ → ℕ} {B y s t : ℕ}
    {Clean : Prop} (_hclean : Clean)
    (hP : ∀ n : ℕ, P n ↔ P (T n))
    (hs : T^[s] B = y) (ht : T^[t] (9 * B - 1) = y) (hy : y < B) :
    P B ↔ P (9 * B - 1) :=
  MergerBridge.bridge_of_common_reach hP hs ht hy

end CleanMergerBridge
