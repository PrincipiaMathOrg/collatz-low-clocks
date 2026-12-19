import Collatz.Community.Ledger.TriplingFullHorizonBallotCensus

/-!
# Prefix count below a binomial tail

For the gate `g C i k := decide (2 ^ i * 256 ^ k < C * 769 ^ k)`, a word of length `5 m` that passes
every prefix test must have more than `3 m` odd steps as soon as
`C * 769 ^ (3 m) ≤ 2 ^ (5 m) * 256 ^ (3 m)`.  With the exact ballot count of
`TriplingFullHorizonBallotCensus` this bounds the number of surviving `n` in the dyadic block
`[2 ^ (5 m), 2 ^ (5 m + 1))` by the binomial tail
`T m = ∑ k ∈ (range (5 m + 1)).filter (3 m ≤ ·), (5 m).choose k`.

* `ballotCount_le_choose`: a gated Pascal count is at most the binomial coefficient, for any gate.
* `prefix_card_le_of_last_gate`: the general form.  If the last gate at length `M + 1` rejects
  every odd count below `c`, the survivors in the block number at most the tail from `c`.
* `prefix_card_le`: the statement of the ticket.
* `gate_six_sixteen`: at `C = 6` and length 16 exactly 18,865 of the 65,536 block points survive.
-/

namespace CollatzConjecture.HeightOnePrefixCount

open Finset CollatzConjecture.FullHorizonOccupancy

/-- The gate: `2 ^ i * 256 ^ k < C * 769 ^ k`. -/
def g (C i k : ℕ) : Bool := decide (2 ^ i * 256 ^ k < C * 769 ^ k)

/-- The binomial tail, with the same literal sum as `HeightOneBinomialMoment.T`. -/
def T (m : ℕ) : ℕ := ∑ k ∈ (range (5 * m + 1)).filter (fun k => 3 * m ≤ k), (5 * m).choose k

/-- A gated Pascal count is at most the unrestricted binomial count. -/
theorem ballotCount_le_choose (gate : ℕ → ℕ → Bool) (m k : ℕ) :
    ballotCount gate m k ≤ m.choose k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [ballotCount]
    | succ k => simp [ballotCount]
  | succ m ih =>
    by_cases pass : gate (m + 1) k = true
    · cases k with
      | zero => simpa [ballotCount, pass] using ih 0
      | succ j =>
        have value : ballotCount gate (m + 1) (j + 1) =
            ballotCount gate m (j + 1) + ballotCount gate m j := by simp [ballotCount, pass]
        rw [value, Nat.choose_succ_succ, Nat.add_comm]
        exact Nat.add_le_add (ih j) (ih (j + 1))
    · simp [ballotCount, pass]

/-- A count whose last gate is closed vanishes. -/
theorem ballotCount_eq_zero_of_gate (gate : ℕ → ℕ → Bool) {M k : ℕ}
    (closed : gate (M + 1) k = false) : ballotCount gate (M + 1) k = 0 := by
  simp [ballotCount, closed]

/-- If the last gate rejects every odd count below `c`, the survivors of all prefix tests in the
dyadic block are at most the binomial tail from `c`. -/
theorem prefix_card_le_of_last_gate (gate : ℕ → ℕ → Bool) {M c : ℕ}
    (closed : ∀ k, k < c → gate (M + 1) k = false) :
    ((Ico (2 ^ (M + 1)) (2 ^ (M + 1 + 1))).filter
      (fun n => prefixPass gate (M + 1) n = true)).card ≤
      ∑ k ∈ (range (M + 1 + 1)).filter (fun k => c ≤ k), (M + 1).choose k := by
  rw [dyadic_ballot_total, sum_filter]
  refine sum_le_sum fun k _ => ?_
  split
  · exact ballotCount_le_choose gate (M + 1) k
  · rw [ballotCount_eq_zero_of_gate gate (closed k (by omega))]

/-- The gate is closed at length `5 m` for every odd count up to `3 m`. -/
theorem gate_closed {C m k : ℕ} (budget : C * 769 ^ (3 * m) ≤ 2 ^ (5 * m) * 256 ^ (3 * m))
    (few : k ≤ 3 * m) : g C (5 * m) k = false := by
  rw [g, decide_eq_false_iff_not, not_lt]
  obtain ⟨j, split⟩ := Nat.exists_eq_add_of_le few
  rw [split, pow_add, pow_add] at budget
  have slope : 256 ^ j ≤ 769 ^ j := Nat.pow_le_pow_left (by norm_num) j
  have positive : 0 < 769 ^ j := by positivity
  have chain : C * 769 ^ k * 769 ^ j ≤ 2 ^ (5 * m) * 256 ^ k * 769 ^ j :=
    calc C * 769 ^ k * 769 ^ j = C * (769 ^ k * 769 ^ j) := by ring
      _ ≤ 2 ^ (5 * m) * (256 ^ k * 256 ^ j) := budget
      _ ≤ 2 ^ (5 * m) * (256 ^ k * 769 ^ j) := by gcongr
      _ = 2 ^ (5 * m) * 256 ^ k * 769 ^ j := by ring
  exact Nat.le_of_mul_le_mul_right chain positive

/-- The statement of the ticket. -/
theorem prefix_card_le {C m : ℕ} (_C_pos : 0 < C) (m_pos : 0 < m)
    (budget : C * 769 ^ (3 * m) ≤ 2 ^ (5 * m) * 256 ^ (3 * m)) :
    ((Ico (2 ^ (5 * m)) (2 ^ (5 * m + 1))).filter
      (fun n => prefixPass (g C) (5 * m) n = true)).card ≤ T m := by
  obtain ⟨M, length⟩ : ∃ M, 5 * m = M + 1 := ⟨5 * m - 1, by omega⟩
  have general := prefix_card_le_of_last_gate (g C) (M := M) (c := 3 * m)
    (fun k few => by rw [← length]; exact gate_closed budget (by omega))
  rw [T, length]
  exact general

/-- At `C = 6` and length 16, exactly 18,865 of the 65,536 points of the block survive. -/
theorem gate_six_sixteen :
    ((Ico (2 ^ 16) (2 ^ 17)).filter (fun n => prefixPass (g 6) 16 n = true)).card = 18865 := by
  rw [dyadic_ballot_total, ← sum_ballotRow]
  decide +kernel

#print axioms prefix_card_le
#print axioms prefix_card_le_of_last_gate
#print axioms ballotCount_le_choose
#print axioms gate_six_sixteen

end CollatzConjecture.HeightOnePrefixCount
