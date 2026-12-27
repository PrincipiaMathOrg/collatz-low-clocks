import Collatz.Community.Ledger.GReturnReceiptCore

/- Physical-budget G-return receipts, ray 40
   (lean-424225be6171), second staged slice. Selector
   residues, G contraction, terminal classes, single-return
   classes, and fee persistence in k. NOT established here:
   the clock-3 arm meeting as ordinary shortcut steps, the
   residue lift to the ray chart, the absolute fee bound
   old(d) < c, or PaidCrossed/Certificate composition.
   Per the critic note, an invariant-uniform payment alone
   does not change Remaining. Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.GReturnArmCore

/-- Selector arithmetic: q % 64 = 5, a = q + 1 gives
    a % 64 = 6, m = a / 2 with m % 4 = 3 and (3m) % 4 = 1,
    the opposite-selector fork conditions of n-ec13efc853. -/
theorem selector_residues {q : ℕ} (hq : q % 64 = 5) :
    (q + 1) % 64 = 6 ∧ ((q + 1) / 2) % 4 = 3 ∧
      (3 * ((q + 1) / 2)) % 4 = 1 := by
  omega

/-- G in closed form on its admissible class:
    y = 6 + 64u gives (9y + 10) / 64 = 9u + 1 exactly,
    and 7 * G(y) ≤ y iff 1 ≤ u. -/
theorem g_closed_form (u : ℕ) :
    (9 * (6 + 64 * u) + 10) / 64 = 9 * u + 1 ∧
      (7 * (9 * u + 1) ≤ 6 + 64 * u ↔ 1 ≤ u) := by
  constructor
  · omega
  · omega

/-- Unit condition: y = 6 + 64u with u % 9 = 4 gives
    y % 9 = 1, and G(y) = 9u + 1 also satisfies
    G(y) % 9 = 1. -/
theorem g_unit_persists {u : ℕ} (hu : u % 9 = 4) :
    (6 + 64 * u) % 9 = 1 ∧ (9 * u + 1) % 9 = 1 := by
  omega

/-- Terminal classes: d % 64 = 18 with d % 9 = 1 gives
    d % 576 = 82; d % 64 = 52 with d % 9 = 1 gives
    d % 576 = 244. -/
theorem terminal_classes {d : ℕ} (h9 : d % 9 = 1) :
    (d % 64 = 18 → d % 576 = 82) ∧
      (d % 64 = 52 → d % 576 = 244) := by
  constructor <;> intro h <;> omega

/-- Single-return classes: q = 581 + 4096u gives
    G(q + 1) = 82 + 576u; q = 1733 + 4096u gives
    G(q + 1) = 244 + 576u, where G(y) = (9y + 10) / 64. -/
theorem single_return_classes (u : ℕ) :
    (9 * (581 + 4096 * u + 1) + 10) / 64 = 82 + 576 * u ∧
      (9 * (1733 + 4096 * u + 1) + 10) / 64 = 244 + 576 * u := by
  constructor <;> omega

/-- Fee persistence in k: if A * (3^k + 1) ≤ B * 4^k then
    A * (3^(k+1) + 1) ≤ B * 4^(k+1), since the left side
    grows by a factor of at most 3 and the right by 4.
    This is the persistence step for
    9K * 2^1119 * (3^k + 1) ≤ 32 * 4^k * 7^n in k. -/
theorem fee_persists {A B k : ℕ}
    (h : A * (3 ^ k + 1) ≤ B * 4 ^ k) :
    A * (3 ^ (k + 1) + 1) ≤ B * 4 ^ (k + 1) := by
  have h1 : A * (3 ^ (k + 1) + 1) ≤ 3 * (A * (3 ^ k + 1)) := by
    rw [pow_succ]
    nlinarith [Nat.zero_le A, Nat.zero_le (3 ^ k)]
  have h2 : 3 * (A * (3 ^ k + 1)) ≤ 3 * (B * 4 ^ k) :=
    Nat.mul_le_mul_left 3 h
  have h3 : 3 * (B * 4 ^ k) ≤ B * 4 ^ (k + 1) := by
    rw [pow_succ]
    nlinarith [Nat.zero_le B, Nat.zero_le (4 ^ k)]
  exact le_trans h1 (le_trans h2 h3)

/-- Composition interface: selector + terminal + fee inputs
    giving the receipt conclusion, as caller hypotheses.
    The PaidCrossed/Certificate identification is NOT
    proved here. -/
theorem arm_package {selector terminal fee paidCrossed : Prop}
    (hs : selector) (ht : terminal) (hf : fee)
    (hpaid : selector → terminal → fee → paidCrossed) :
    paidCrossed :=
  hpaid hs ht hf

end CollatzConjecture.GReturnArmCore
