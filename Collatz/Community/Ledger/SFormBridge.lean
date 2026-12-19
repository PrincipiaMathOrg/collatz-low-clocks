import Mathlib
import Collatz.Community.Ledger.AdmissibleBridge

namespace SFormBridge

/-- S-form purchase bridge: admissible `c < B` carried explicitly;
equivalence follows from clean common reach and invariance. -/
theorem bridge_of_sform_purchase {P : ℕ → Prop} {T W : ℕ → ℕ}
    {B c y s t : ℕ} {Clean : Prop} (hclean : Clean)
    (hcpos : 0 < c) (hc9 : c % 9 = 1) (hW : W c < W B) (_hcB : c < B)
    (hP : ∀ n : ℕ, P n ↔ P (T n))
    (hs : T^[s] B = y) (ht : T^[t] (9 * B - 1) = y) (hy : y < B) :
    P B ↔ P (9 * B - 1) :=
  AdmissibleBridge.bridge_of_admissible_clean hclean hcpos hc9 hW hP hs ht hy

end SFormBridge
