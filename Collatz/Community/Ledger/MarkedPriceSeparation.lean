import Mathlib

/-! # Marked price separation (part lean-5cca6cb4f3dc)

Abstract price `old` with a mark: marked `c` cost `old c = c`, retained `c` cost
`old c = K * stock c`, and eligible retained `c` have `1 ≤ stock c`. For a marked buyer `B`
(`old B = B`) with `B ≤ K`, any eligible `d` with `old d < old B` is marked and `d < B`
(`cheaper_marked`). If moreover retained stock dominates size (`d ≤ stock d`), a retained `d`
with `old d < B` has `K * d < B` (`retained_small`); with `B ≤ K` there is none. Instantiations:
`Row314CostlyTerminalLift.at_retained` / `at_discount` for the two price forms and
`Row303WeightFloor.weight_floor` for the stock floor. -/

namespace CollatzConjecture.MarkedPriceSeparation

/-- A cheaper eligible helper below a marked buyer is itself marked and smaller. -/
theorem cheaper_marked {old stock : ℕ → ℕ} {Marked : ℕ → Prop} {K B d : ℕ}
    (marked_price : ∀ c, Marked c → old c = c)
    (retained_price : ∀ c, ¬Marked c → old c = K*stock c)
    (eligible : ¬Marked d → 1 ≤ stock d)
    (buyer : Marked B) (cap : B ≤ K) (cheaper : old d < old B) :
    Marked d ∧ d < B := by
  rw [marked_price B buyer] at cheaper
  by_cases m : Marked d
  · rw [marked_price d m] at cheaper
    exact ⟨m, cheaper⟩
  · exfalso
    rw [retained_price d m] at cheaper
    have : K ≤ K*stock d := Nat.le_mul_of_pos_right K (eligible m)
    omega

/-- With stock dominating size, a retained helper below `B` satisfies `K * d < B`. -/
theorem retained_small {old stock : ℕ → ℕ} {Marked : ℕ → Prop} {K B d : ℕ}
    (retained_price : ∀ c, ¬Marked c → old c = K*stock c)
    (floor : d ≤ stock d) (retained : ¬Marked d) (cheaper : old d < B) :
    K*d < B := by
  rw [retained_price d retained] at cheaper
  exact lt_of_le_of_lt (Nat.mul_le_mul_left K floor) cheaper

/-- The same, divided: `d < B / K` when `0 < K`. -/
theorem retained_lt_div {old stock : ℕ → ℕ} {Marked : ℕ → Prop} {K B d : ℕ} (kp : 0 < K)
    (retained_price : ∀ c, ¬Marked c → old c = K*stock c)
    (floor : d ≤ stock d) (retained : ¬Marked d) (cheaper : old d < B) :
    d < (B+K-1)/K := by
  have h := retained_small retained_price floor retained cheaper
  rw [Nat.lt_div_iff_mul_lt (by omega)]
  rw [Nat.mul_comm]
  omega
  
#print axioms cheaper_marked
#print axioms retained_small
end CollatzConjecture.MarkedPriceSeparation
