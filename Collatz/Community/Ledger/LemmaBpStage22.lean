import Mathlib

/- [lean-b] lean-84f721523815 stage22 abstract core (DRAFT, gated
   behind chain1100; do not submit manually).
   Ca excess two-step gap 8*3^oa and strict increase over two steps.
   Abstract-conditional only: Gamma NOT established;
   oa <= 5 => q = 2 FALSE without Even q. -/

namespace LemmaBpStage22

theorem ca_excess_succ_succ_sub (e0 oa ob : ℕ) :
    ((2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ (oa + 2) : ℤ)
      - ((2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa)
    = 8 * 3 ^ oa := by
  have h1 : (3 : ℤ) ^ (oa + 2) = 9 * 3 ^ oa := by
    rw [pow_add]
    norm_num
    ring
  rw [h1]
  ring

theorem ca_excess_lt_succ_succ (e0 oa ob : ℕ) :
    ((2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa : ℤ)
      < (2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ (oa + 2) := by
  have h := ca_excess_succ_succ_sub e0 oa ob
  have hpos : (0 : ℤ) < 8 * 3 ^ oa := by positivity
  linarith

end LemmaBpStage22
