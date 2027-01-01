import Mathlib

/- [lean-b] lean-84f721523815 stage51 abstract core (DRAFT, gated;
   do not submit manually).
   Ca excess thirtyone-step gap 617673396283946*3^oa and strict increase over thirtyone steps.
   Abstract-conditional only: Gamma NOT established;
   oa <= 5 => q = 2 FALSE without Even q. -/

namespace LemmaBpStage51

theorem ca_excess_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_sub (e0 oa ob : ℕ) :
    ((2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ (oa + 31) : ℤ)
      - ((2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa)
    = 617673396283946 * 3 ^ oa := by
  have h1 : (3 : ℤ) ^ (oa + 31) = 617673396283947 * 3 ^ oa := by
    rw [pow_add]
    norm_num
    ring
  rw [h1]
  ring

theorem ca_excess_lt_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ (e0 oa ob : ℕ) :
    ((2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa : ℤ)
      < (2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ (oa + 31) := by
  have h := ca_excess_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_succ_sub e0 oa ob
  have hpos : (0 : ℤ) < 617673396283946 * 3 ^ oa := by positivity
  linarith

end LemmaBpStage51
