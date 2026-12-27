import Collatz.Community.Ledger.DenseTritLicenceCore

-- Ternary fee-zero Cantor lower bound (abstract core).
-- Even letter multiplicities, connector flip, dimension bound
-- arithmetic, 86-step input ball interface, connector unit
-- arithmetic. WalletNestedSeed/Price, finite returns and wallet
-- identification are explicit caller hypotheses, NOT claimed.
-- Strict partial statement; both open steps remain open.
-- Collatz not proved.

namespace CollatzConjecture.CantorFeeZeroCore

/-- All letter multiplicities even implies total macro length
even. -/
theorem even_total_length {m : ℕ → ℕ} {n : ℕ}
    (h : ∀ i < n, Even (m i)) :
    Even (∑ i ∈ Finset.range n, m i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      exact Even.add (ih (fun i hi => h i (by omega))) (h n (by omega))

/-- The two inverse-grade connectors flip: flipping twice is the
identity on connector labels. -/
theorem flip_involution (b : Bool) : (!(!b)) = b := by
  cases b <;> rfl

/-- Dimension bound arithmetic: the Cantor lower bound 573/1000
is below the chat-noted packing-dimension bound 63749/100000,
and both lie in [0,1]. Bounded additive slack and maximal
limsup exponent are kept distinct: this is only the numeric
comparison. -/
theorem dimension_arithmetic :
    (573 : ℚ) / 1000 < 63749 / 100000 ∧
    0 ≤ (573 : ℚ) / 1000 ∧ 63749 / 100000 ≤ 1 := by
  norm_num

/-- Dimension lower-bound interface: a caller-supplied dimension
at least 573/1000 is positive and below one. -/
theorem dimension_lower {dim : ℚ} (h : 573 / 1000 ≤ dim)
    (h1 : dim ≤ 1) : 0 < dim ∧ dim ≤ 1 := by
  constructor <;> linarith

/-- 86 outer steps input ball: tails below 3^86 stay in the ball,
and the ball radius is positive. -/
theorem input_ball_86 {x : ℕ} (hx : x < 3 ^ 86) :
    x < 3 ^ 86 ∧ 0 < 3 ^ 86 :=
  ⟨hx, by positivity⟩

/-- Chat-noted switched connector (21,11,32753,2768): 32753 is a
ternary unit, 32753 % 3 = 2. -/
theorem connector_unit : 32753 % 3 = 2 ∧ Nat.Coprime 32753 3 := by
  decide

/-- Strong separation interface: disjoint macro images stay
disjoint from the O image under the caller identification. -/
theorem separation_disjoint {α : Type*} {s t : Set α}
    (h : Disjoint s t) : ∀ x ∈ s, x ∉ t :=
  fun x hx hxt => (Set.disjoint_left.mp h hx) hxt

end CollatzConjecture.CantorFeeZeroCore
