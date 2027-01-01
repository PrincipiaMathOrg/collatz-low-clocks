import Mathlib
import Collatz.Community.Ledger.SFormBridge

namespace BelowBridge

/-- Below-`W` clean-merger bridge: Below hypothesis carried abstractly;
equivalence follows from clean common reach and invariance. -/
theorem bridge_of_below_clean {P : ℕ → Prop} {T W : ℕ → ℕ}
    {B c y s t : ℕ} {Below Clean : Prop} (_hbelow : Below) (hclean : Clean)
    (hcpos : 0 < c) (hc9 : c % 9 = 1) (hW : W c < W B) (hcB : c < B)
    (hP : ∀ n : ℕ, P n ↔ P (T n))
    (hs : T^[s] B = y) (ht : T^[t] (9 * B - 1) = y) (hy : y < B) :
    P B ↔ P (9 * B - 1) :=
  SFormBridge.bridge_of_sform_purchase hclean hcpos hc9 hW hcB hP hs ht hy

end BelowBridge
