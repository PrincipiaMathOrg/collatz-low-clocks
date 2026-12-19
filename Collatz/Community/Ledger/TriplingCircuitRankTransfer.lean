import Collatz.Community.Ledger.TriplingCircuitLedgerBridge

/-! # Rank Transfer for Arbitrary-Depth Circuit Receipts

`TriplingCircuitLedgerBridge` discharges the Row 314 callbacks against arbitrary-depth
balanced meeting circuits at ONE fixed rank `W`. The campaign objective ("local proofs at
different ranks combine only via a proved transfer") needs the missing comparison lemma.

`CircuitDischarged W b x` mentions the rank `W` only in its `cheaper` cut `W x < W b`, and that
cut is monotone in `W`. So the transfer is immediate by induction on the closure: if `W'` is
pointwise no more expensive than `W` and the two ranks agree at the caller `b` itself, then

  `CircuitDischarged W b x -> CircuitDischarged W' b x`   (`CircuitDischarged.mono_rank`),

hence `Uniform W b -> Uniform W' b` at the same caller (`uniform_transfer`).

Note the direction. If `W' c <= W c` everywhere and `W' b = W b`, then the helper set of `W'`,
`{c | W' c < W b}`, CONTAINS the helper set of `W`, `{c | W c < W b}`: the cheaper rank has
more, not fewer, eligible helpers. So a discharge proved at the expensive rank replays at every
uniformly cheaper rank that agrees at the caller, without replaying a single circuit, and the
reverse direction is not available (a cheap-rank proof does not transfer up).
-/

namespace CollatzConjecture.TriplingCircuitRankTransfer

open LinkReachWall (Meets)
open TriplingRankWall (Uniform)
open TriplingCircuitLedgerBridge (CircuitDischarged uniform_of_circuitDischarged)

/-! ## Section 1: Rank-Comparison Transfer for the Circuit Closure -/

/-- **Rank transfer for the arbitrary-depth circuit closure.** If `W'` is pointwise no more
expensive than `W` and the two ranks agree at the caller `b`, then every
`CircuitDischarged W b x` proof replays at `W'`: the `cheaper` cut is the only rank-sensitive
clause of the closure, and it survives because `W' x <= W x < W b = W' b`. -/
theorem CircuitDischarged.mono_rank {W W' : ℕ → ℕ} {b x : ℕ}
    (hb : W' b = W b) (hle : ∀ c, W' c ≤ W c) (hd : CircuitDischarged W b x) :
    CircuitDischarged W' b x := by
  induction hd with
  | cheaper hpos hmod hW =>
      exact CircuitDischarged.cheaper hpos hmod (by rw [hb]; exact lt_of_le_of_lt (hle _) hW)
  | circuit C uncancelled cancelled hperm hmod_unc hsub ih =>
      exact CircuitDischarged.circuit C uncancelled cancelled hperm hmod_unc ih

/-- **`Uniform` transfers to every uniformly cheaper rank at the same caller.** -/
theorem uniform_transfer {W W' : ℕ → ℕ} {b : ℕ}
    (hb : W' b = W b) (hle : ∀ c, W' c ≤ W c) (hd : CircuitDischarged W b b) :
    Uniform W' b :=
  uniform_of_circuitDischarged (CircuitDischarged.mono_rank hb hle hd)

/-! ## Section 2: The Direct-Meeting Case of the Closure, at Any Rank -/

/-- A direct orbit meeting `Meets b (9 * b - 1)` is a one-vertex balanced circuit, so it is
`Uniform` at EVERY rank `W`, with no cheaper-helper premise at all. -/
theorem uniform_of_meets {W : ℕ → ℕ} {b : ℕ} (hm : Meets b (9 * b - 1)) : Uniform W b :=
  uniform_of_circuitDischarged (CircuitDischarged.of_meets hm)

#print axioms CircuitDischarged.mono_rank
#print axioms uniform_transfer
#print axioms uniform_of_meets

end CollatzConjecture.TriplingCircuitRankTransfer
