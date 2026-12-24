import Mathlib.Tactic

namespace CollatzConjecture.GapTransferMonotonicity

/-- Gap transfer by previous monotonicity: if the internal blocked
    parameter `c` does not exceed the previous parameter `b`, and the
    gap functional is monotone, then the gap at `c` is at most the
    gap at `b`. -/
theorem gap_transfer {G : ℤ → ℤ} (hG : Monotone G)
    {c b : ℤ} (h : c ≤ b) : G c ≤ G b :=
  hG h

/-- Blocked form: if the previous gap is within budget and `c ≤ b`,
    the internal gap is within budget. -/
theorem gap_blocked_transfer {G : ℤ → ℤ} (hG : Monotone G)
    {c b B : ℤ} (h : c ≤ b) (hb : G b ≤ B) : G c ≤ B :=
  le_trans (hG h) hb

/-- Resonant slope form: scaling the parameter by a positive resonant
    slope power `r^H` preserves the order, hence the gap transfer. -/
theorem gap_transfer_scaled {G : ℤ → ℤ} (hG : Monotone G)
    {r : ℤ} (hr : 0 < r) (H : ℕ) {c b : ℤ} (h : c ≤ b) :
    G (r ^ H * c) ≤ G (r ^ H * b) := by
  apply hG
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- In-scope parameter form: transfer holds inside any scope predicate
    containing both parameters. -/
theorem gap_transfer_in_scope {G : ℤ → ℤ} (hG : Monotone G)
    {S : ℤ → Prop} {c b : ℤ} (_hc : S c) (_hb : S b) (h : c ≤ b) :
    G c ≤ G b :=
  hG h

/-- Chain form: a decreasing chain of previous parameters transfers
    the gap bound from the largest to the smallest. -/
theorem gap_transfer_chain {G : ℤ → ℤ} (hG : Monotone G)
    {c b d : ℤ} (h1 : c ≤ b) (h2 : b ≤ d) : G c ≤ G d :=
  hG (le_trans h1 h2)

end CollatzConjecture.GapTransferMonotonicity
