import Mathlib
import Collatz.Community.Ledger.Fc012GapConcrete

/-! Fc012SandwichWeak stage11 prep DO-NOT-SUBMIT until Fc012GapConcrete
stage8 lands. Weak conditional sandwich for lean-0f0d6887cae1: if the
EACD supplier only gives A<=3/V (not A<=29/10/V), the honest lower
bound is 5/8-41/10/V, giving 1/V<=5/8-S<=41/10/V with the F_s upper
bound as explicit hypothesis. E_peak identification NOT established. -/
namespace Fc012SandwichWeak

theorem sandwich_weak {s : ℕ} {S : ℝ}
    (hlo : 5 / 8 - 41 / 10 / (3 / 2 : ℝ) ^ s ≤ S)
    (hhi : S ≤ 5 / 8 - 1 / (3 / 2 : ℝ) ^ s) :
    1 / (3 / 2 : ℝ) ^ s ≤ 5 / 8 - S
      ∧ 5 / 8 - S ≤ 41 / 10 / (3 / 2 : ℝ) ^ s := by
  constructor <;> linarith

theorem sandwich_weak_width (s : ℕ) :
    (5 / 8 - 1 / (3 / 2 : ℝ) ^ s)
        - (5 / 8 - 41 / 10 / (3 / 2 : ℝ) ^ s)
      = 31 / 10 / (3 / 2 : ℝ) ^ s := by
  ring

end Fc012SandwichWeak
