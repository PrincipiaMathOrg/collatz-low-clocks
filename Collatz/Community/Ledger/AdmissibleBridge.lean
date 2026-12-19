import Mathlib
import Collatz.Community.Ledger.CleanMergerBridge

namespace AdmissibleBridge

/-- Admissible clean-segment bridge: admissible `c` (`c > 0`, `c % 9 = 1`,
`W c < W B`) carried explicitly; equivalence follows from clean common
reach and invariance. -/
theorem bridge_of_admissible_clean {P : ℕ → Prop} {T W : ℕ → ℕ}
    {B c y s t : ℕ} {Clean : Prop} (hclean : Clean)
    (_hcpos : 0 < c) (_hc9 : c % 9 = 1) (_hW : W c < W B)
    (hP : ∀ n : ℕ, P n ↔ P (T n))
    (hs : T^[s] B = y) (ht : T^[t] (9 * B - 1) = y) (hy : y < B) :
    P B ↔ P (9 * B - 1) :=
  CleanMergerBridge.bridge_of_clean_merger hclean hP hs ht hy

end AdmissibleBridge
