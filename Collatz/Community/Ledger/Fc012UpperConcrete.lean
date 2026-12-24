import Mathlib
import Collatz.Community.Ledger.Fc012Params
import Collatz.Community.Ledger.Fc012UpperAlgebra
import Collatz.Community.Ledger.Fc012FsBound

/-! Fc012UpperConcrete stage10 prep DO-NOT-SUBMIT until Fc012Params
stage4+5+6 lands (Fc012UpperAlgebra/Fc012FsBound already landed).
Concrete-parameter upper assembly for lean-0f0d6887cae1 item (2):
at V=(3/2)^s (s>=4), U=(3/2)^(t+2), w=(1/2)^(s+2+delta) (delta>=2),
the applicable pair bound (F_r if U>=3V/2, else F_s) is <= 5/8-1/V.
Identification of F_r/F_s with E_peak/V and the sup over delta,t are
explicitly NOT established by this file. -/
namespace Fc012UpperConcrete

open Fc012Params Fc012UpperAlgebra Fc012FsBound

theorem pairR_upper_concrete {s t : ℕ} (hs : 4 ≤ s)
    (hU : 3 * (3 / 2 : ℝ) ^ s / 2 ≤ (3 / 2 : ℝ) ^ (t + 2)) :
    (5 * (3 / 2 : ℝ) ^ s - 12) * ((3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s - 1)
        / ((3 / 2 : ℝ) ^ s
          * (8 * (3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
            - 9 * (3 / 2 : ℝ) ^ s - 4))
      ≤ 5 / 8 - 1 / (3 / 2 : ℝ) ^ s :=
  pairR_upper (V_ge hs) hU

theorem pairF_s_upper_concrete {s t delta : ℕ} (hs : 4 ≤ s)
    (hd : 2 ≤ delta)
    (hU : (3 / 2 : ℝ) ^ (t + 2) < 3 * (3 / 2 : ℝ) ^ s / 2) :
    3 * (4 * (1 / 2 : ℝ) ^ (s + 2 + delta) - 1)
        * ((3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s - 1)
        * ((3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
          * (1 / 2 : ℝ) ^ (s + 2 + delta) - 1)
        / ((3 / 2 : ℝ) ^ s
          * (5 * (3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
              * (1 / 2 : ℝ) ^ (s + 2 + delta)
            - 2 * (3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
            - (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (s + 2 + delta)
            + (3 / 2 : ℝ) ^ s
            - 4 * (1 / 2 : ℝ) ^ (s + 2 + delta) + 1))
      ≤ 5 / 8 - 1 / (3 / 2 : ℝ) ^ s :=
  pairF_s_upper (V_ge hs) (U_ge_one t) hU (by positivity)
    (w_le hs hd) (Vw_le hs hd)

theorem pair_upper_cases {s t delta : ℕ} (hs : 4 ≤ s)
    (hd : 2 ≤ delta) :
    (3 * (3 / 2 : ℝ) ^ s / 2 ≤ (3 / 2 : ℝ) ^ (t + 2)
      ∧ (5 * (3 / 2 : ℝ) ^ s - 12)
          * ((3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s - 1)
          / ((3 / 2 : ℝ) ^ s
            * (8 * (3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
              - 9 * (3 / 2 : ℝ) ^ s - 4))
        ≤ 5 / 8 - 1 / (3 / 2 : ℝ) ^ s)
    ∨ ((3 / 2 : ℝ) ^ (t + 2) < 3 * (3 / 2 : ℝ) ^ s / 2
      ∧ 3 * (4 * (1 / 2 : ℝ) ^ (s + 2 + delta) - 1)
          * ((3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s - 1)
          * ((3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
            * (1 / 2 : ℝ) ^ (s + 2 + delta) - 1)
          / ((3 / 2 : ℝ) ^ s
            * (5 * (3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
                * (1 / 2 : ℝ) ^ (s + 2 + delta)
              - 2 * (3 / 2 : ℝ) ^ (t + 2) * (3 / 2 : ℝ) ^ s
              - (3 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ (s + 2 + delta)
              + (3 / 2 : ℝ) ^ s
              - 4 * (1 / 2 : ℝ) ^ (s + 2 + delta) + 1))
        ≤ 5 / 8 - 1 / (3 / 2 : ℝ) ^ s) := by
  by_cases h : 3 * (3 / 2 : ℝ) ^ s / 2 ≤ (3 / 2 : ℝ) ^ (t + 2)
  · exact Or.inl ⟨h, pairR_upper_concrete hs h⟩
  · exact Or.inr ⟨not_le.mp h, pairF_s_upper_concrete hs hd (not_le.mp h)⟩

end Fc012UpperConcrete
