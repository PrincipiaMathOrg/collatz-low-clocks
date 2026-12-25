import Mathlib

/- [lean-b] lean-84f721523815 stage15 abstract core (DRAFT, gated
   behind chain0500; do not submit manually).
   Excess antisymmetry under oa/ob swap. Abstract-conditional only:
   Gamma NOT established; oa <= 5 => q = 2 FALSE without Even q. -/

namespace LemmaBpStage15

theorem excess_diff (e0 oa ob : ℕ) (hob : 1 ≤ ob) :
    3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ)
      - ((2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa)
      = 3 ^ ob - 3 ^ oa := by
  obtain ⟨m, rfl⟩ : ∃ m, ob = m + 1 := ⟨ob - 1, by omega⟩
  have hsplit : e0 + (m + 1) - 1 = e0 + m := by omega
  rw [hsplit]
  simp only [Nat.add_sub_cancel]
  have h2 : (2 : ℤ) ^ (e0 + m) = 2 ^ e0 * 2 ^ m := by rw [pow_add]
  have h3 : (3 : ℤ) ^ (m + 1) = 3 * 3 ^ m := by rw [pow_succ]; ring
  rw [h2, h3]
  ring


theorem excess_add_swap (e0 oa ob : ℕ) (hoa : 1 ≤ oa) (hob : 1 ≤ ob) :
    (3 * 2 ^ e0 * (3 ^ (ob - 1) - 2 ^ (ob - 1) : ℤ)
      - ((2 ^ e0 - 1) * 3 ^ ob - 3 * 2 ^ (e0 + ob - 1) + 3 ^ oa))
      + (3 * 2 ^ e0 * (3 ^ (oa - 1) - 2 ^ (oa - 1) : ℤ)
      - ((2 ^ e0 - 1) * 3 ^ oa - 3 * 2 ^ (e0 + oa - 1) + 3 ^ ob)) = 0 := by
  rw [excess_diff e0 oa ob hob, excess_diff e0 ob oa hoa]
  ring

end LemmaBpStage15
