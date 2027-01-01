import Collatz.Ledger.TriplingJointReturnClosure
import Collatz.Reduction
import Collatz.Ledger.Row314CircuitFrontier
import Collatz.Ledger.Row314BuyerTransfers

/-!
# Tripling descent route

The priority route of the campaign. It is a strong induction on a tripling weight: Collatz holds once convergence agrees at
`b` and `9 * b - 1` for every admissible base `b ≡ 1 mod 9`, assuming agreement at every base of smaller weight. The ledger
(`Tripling*.lean`, all sorry-free, standard axioms) closes the deep dyadic classes, the upper clocks `g ≥ 26` (one clock at
a time, with families split off at the harder clocks 65, 29 and 25), the lower widths `s ≥ 150`, and many further families;
the most reduced conclusion is `collatz_of_jointReturnComplement`. What remains is `TriplingJointReturnRemaining`: binary
depth `d ≤ 39`, first upper halving run `2 ≤ g < 26` (clock 25 only on its listed exceptions, clock 24 only at phase `≤ 2`
or `≥ 11`), first lower difference `2 ≤ s < 150`, three orderings of `g`, `a`, `s`, each with an unbounded odd cofactor.
Since `2 ≤ g` is built into `TriplingFiniteUpperParameters`, closing every clock `g = 25, …, 2` empties the remaining set and
proves the official statement.

This file splits the remaining set into nine branch steps, by ordering (upper first `g < a`, tied `g = a < s`, lower first
`a < g`) and depth band (`d = 0`, `1 ≤ d ≤ 4`, `5 ≤ d`). `JointBranch` follows Joshua Alsalihi's patch (thread 'Lean',
09:17 UTC): it carries no numeric bounds on `g` or `s`, since each branch step also receives `TriplingJointReturnRemaining b`,
which carries the current bounds. `remaining_branch` reads the parameters and the final `s`/`a` block of the existential
without unfolding anything at default transparency, so new `¬ …Covered` conjuncts and clock guards in the ledger do not
break it. Proving the nine `sorry`s proves the official statement. Close a branch with one certificate valid for the whole
branch, never one residue class at a time; a shallow progression with no smaller-weight certificate at any depth kills the
route.
-/

namespace CollatzConjecture.Routes.TriplingDescent

/-- The common-rank conclusion after removing funded Floor chains and
comparisons proved by cancellation of affine chains at the original caller. -/
theorem collatz_of_circuit_frontier {L : ℕ} (big : 2^77<L)
    (one : Row314CircuitFrontier.HeightOne L ReachesOne)
    (two : Row314CircuitFrontier.HeightTwo L ReachesOne) :
    ∀ n : ℕ, 0<n → ∃ m, collatzStep^[m] n = 1 :=
  Row314CircuitFrontier.collatz_of_remaining big one two


/-- The current one-rank route retains the two callbacks separately so their
proofs can be checked at the same caller weight. -/
theorem collatz_of_buyer_transfers {L : ℕ} (big : 2^77<L)
    (one : Row314BuyerTransfers.HeightOne L ReachesOne)
    (two : Row314BuyerTransfers.HeightTwo L ReachesOne) :
    ∀ n : ℕ, 0<n → ∃ m, collatzStep^[m] n = 1 :=
  Row314BuyerTransfers.collatz_of_callbacks big one two


/-- A remaining base whose finite parameters lie in ordering `k` and depth band `j`. -/
def JointBranch (k j b : ℕ) : Prop :=
  ∃ d u g v s t a z : ℕ, TriplingFiniteUpperParameters b d u g v ∧
    g < triplingUpperDirectThreshold d (triplingFiniteUpperPhase d u) ∧
    u = u % 4 + 2 ^ s * t ∧ Odd t ∧ 2 ≤ s ∧
    3 ^ (triplingFiniteUpperPhase d u) * (u % 4) = 1 + 2 ^ a * z ∧ Odd z ∧
    ((k = 0 ∧ g < a ∧ s = g) ∨ (k = 1 ∧ g = a ∧ a < s) ∨ (k = 2 ∧ a < g ∧ s = a)) ∧
    ((j = 0 ∧ d = 0) ∨ (j = 1 ∧ 1 ≤ d ∧ d ≤ 4) ∨ (j = 2 ∧ 5 ≤ d))

/-- The induction step on one branch of the remaining set. -/
def BranchStep (k j : ℕ) : Prop :=
  ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b → TriplingJointReturnRemaining b →
    JointBranch k j b → TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne b →
    (ReachesOne b ↔ ReachesOne (9 * b - 1))

/-- Every remaining base lies in one of the nine branches. -/
theorem remaining_branch {b : ℕ} (h : TriplingJointReturnRemaining b) :
    ∃ k j, k < 3 ∧ j < 3 ∧ JointBranch k j b := by
  unfold TriplingJointReturnRemaining at h
  repeat (replace h := (show _ ∧ _ from h).2)
  obtain ⟨d, u, g, v, s, t, a, z, hrest⟩ := h
  have hP : TriplingFiniteUpperParameters b d u g v := hrest.1
  have h1 : g < triplingUpperDirectThreshold d (triplingFiniteUpperPhase d u) := hrest.2.1
  have htail : u = u % 4 + 2 ^ s * t ∧ Odd t ∧ 2 ≤ s ∧ s < 150 ∧
      3 ^ (triplingFiniteUpperPhase d u) * (u % 4) = 1 + 2 ^ a * z ∧ Odd z ∧
      ((g < a ∧ s = g) ∨ (g = a ∧ a < s) ∨ (a < g ∧ s = a)) := by
    repeat (first | (with_reducible exact hrest) | replace hrest := (show _ ∧ _ from hrest).2)
  obtain ⟨h3, h4, h5, -, h7, h8, hord⟩ := htail
  have mk : ∀ k j, ((k = 0 ∧ g < a ∧ s = g) ∨ (k = 1 ∧ g = a ∧ a < s) ∨ (k = 2 ∧ a < g ∧ s = a)) →
      ((j = 0 ∧ d = 0) ∨ (j = 1 ∧ 1 ≤ d ∧ d ≤ 4) ∨ (j = 2 ∧ 5 ≤ d)) → JointBranch k j b :=
    fun k j hk hj => ⟨d, u, g, v, s, t, a, z, hP, h1, h3, h4, h5, h7, h8, hk, hj⟩
  have hd : d = 0 ∨ (1 ≤ d ∧ d ≤ 4) ∨ 5 ≤ d := by omega
  rcases hord with ho | ho | ho <;> rcases hd with hd | hd | hd
  · exact ⟨0, 0, by decide, by decide, mk 0 0 (.inl ⟨rfl, ho⟩) (.inl ⟨rfl, hd⟩)⟩
  · exact ⟨0, 1, by decide, by decide, mk 0 1 (.inl ⟨rfl, ho⟩) (.inr (.inl ⟨rfl, hd⟩))⟩
  · exact ⟨0, 2, by decide, by decide, mk 0 2 (.inl ⟨rfl, ho⟩) (.inr (.inr ⟨rfl, hd⟩))⟩
  · exact ⟨1, 0, by decide, by decide, mk 1 0 (.inr (.inl ⟨rfl, ho⟩)) (.inl ⟨rfl, hd⟩)⟩
  · exact ⟨1, 1, by decide, by decide, mk 1 1 (.inr (.inl ⟨rfl, ho⟩)) (.inr (.inl ⟨rfl, hd⟩))⟩
  · exact ⟨1, 2, by decide, by decide, mk 1 2 (.inr (.inl ⟨rfl, ho⟩)) (.inr (.inr ⟨rfl, hd⟩))⟩
  · exact ⟨2, 0, by decide, by decide, mk 2 0 (.inr (.inr ⟨rfl, ho⟩)) (.inl ⟨rfl, hd⟩)⟩
  · exact ⟨2, 1, by decide, by decide, mk 2 1 (.inr (.inr ⟨rfl, ho⟩)) (.inr (.inl ⟨rfl, hd⟩))⟩
  · exact ⟨2, 2, by decide, by decide, mk 2 2 (.inr (.inr ⟨rfl, ho⟩)) (.inr (.inr ⟨rfl, hd⟩))⟩

/-- Open branch: upper run breaks first (`g < a`, `s = g`) at binary depth `d = 0`. -/
theorem upperFirst_depthZero : BranchStep 0 0 := by
  sorry

/-- Open branch: upper run breaks first (`g < a`, `s = g`) at binary depth `1 ≤ d ≤ 4`. -/
theorem upperFirst_shallowDepth : BranchStep 0 1 := by
  sorry

/-- Open branch: upper run breaks first (`g < a`, `s = g`) at binary depth `5 ≤ d ≤ 39`. -/
theorem upperFirst_deepDepth : BranchStep 0 2 := by
  sorry

/-- Open branch: tied first break (`g = a < s`) at binary depth `d = 0`. -/
theorem tied_depthZero : BranchStep 1 0 := by
  sorry

/-- Open branch: tied first break (`g = a < s`) at binary depth `1 ≤ d ≤ 4`. -/
theorem tied_shallowDepth : BranchStep 1 1 := by
  sorry

/-- Open branch: tied first break (`g = a < s`) at binary depth `5 ≤ d ≤ 39`. -/
theorem tied_deepDepth : BranchStep 1 2 := by
  sorry

/-- Open branch: lower reference breaks first (`a < g`, `s = a`) at binary depth `d = 0`. -/
theorem lowerFirst_depthZero : BranchStep 2 0 := by
  sorry

/-- Open branch: lower reference breaks first (`a < g`, `s = a`) at binary depth `1 ≤ d ≤ 4`. -/
theorem lowerFirst_shallowDepth : BranchStep 2 1 := by
  sorry

/-- Open branch: lower reference breaks first (`a < g`, `s = a`) at binary depth `5 ≤ d ≤ 39`. -/
theorem lowerFirst_deepDepth : BranchStep 2 2 := by
  sorry

/-- The induction step on the whole remaining set, from the nine branches. -/
theorem remaining_step : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
    TriplingJointReturnRemaining b → TriplingAgreementBelowWith shallowAdaptiveTriplingWeight ReachesOne b →
    (ReachesOne b ↔ ReachesOne (9 * b - 1)) := by
  intro b hb hb9 hcov hrem hbelow
  obtain ⟨k, j, hk, hj, hbr⟩ := remaining_branch hrem
  have steps : BranchStep k j := by
    interval_cases k <;> interval_cases j
    exacts [upperFirst_depthZero, upperFirst_shallowDepth, upperFirst_deepDepth,
      tied_depthZero, tied_shallowDepth, tied_deepDepth,
      lowerFirst_depthZero, lowerFirst_shallowDepth, lowerFirst_deepDepth]
  exact steps b hb hb9 hcov hrem hbr hbelow

theorem collatz (n : ℕ) (hn : 0 < n) : ∃ m, collatzStep^[m] n = 1 :=
  collatz_of_jointReturnComplement remaining_step n hn

theorem openSteps : NoNontrivialCycle ∧ NoDivergentOrbit :=
  open_steps_of_collatz collatz

/-- The open step of the first version of this route (agreement under `triplingWeight` outside `TriplingDeep`), kept as a
corollary of `collatz`; it is no longer on the route's path. -/
theorem shallow_weighted_step : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingDeep b →
    TriplingAgreementBelow ReachesOne b → (ReachesOne b ↔ ReachesOne (9 * b - 1)) :=
  fun b hb _ _ _ => iff_of_true (collatz b hb) (collatz (9 * b - 1) (by omega))

end CollatzConjecture.Routes.TriplingDescent
