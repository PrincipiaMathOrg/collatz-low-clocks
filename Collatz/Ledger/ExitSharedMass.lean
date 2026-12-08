import Collatz.Ledger.LastExit

/-!
# The probability that two starts reach a common exit candidate

Each orbit that hits a finite candidate set reaches a candidate that is
reachable from every other candidate on that orbit. This turns bounds
on individual predecessor proportions into bounds on a two-start event.
-/

namespace CollatzConjecture

open Function

private theorem exit_reaches_trans {x y z : ℕ} (hxy : reachesTarget y x)
    (hyz : reachesTarget z y) : reachesTarget z x := by
  obtain ⟨i, hi⟩ := hxy
  obtain ⟨j, hj⟩ := hyz
  exact ⟨j + i, by rwa [iterate_add_apply, hi]⟩

private theorem targets_on_same_orbit_comparable {x y z : ℕ} (hy : reachesTarget y x)
    (hz : reachesTarget z x) : reachesTarget z y ∨ reachesTarget y z := by
  obtain ⟨i, hi⟩ := hy
  obtain ⟨j, hj⟩ := hz
  rcases le_total i j with h | h
  · left
    refine ⟨j - i, ?_⟩
    rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel h, hj]
  · right
    refine ⟨i - j, ?_⟩
    rw [← hj, ← iterate_add_apply, Nat.sub_add_cancel h, hi]

private theorem exists_dominating_reached_target (s : Finset ℕ) (x : ℕ)
    (hne : s.Nonempty) (hs : ∀ y ∈ s, reachesTarget y x) :
    ∃ z ∈ s, ∀ y ∈ s, reachesTarget z y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hne
  | @insert a s _ ih =>
    have ha := hs a (Finset.mem_insert_self _ _)
    by_cases hne' : s.Nonempty
    · obtain ⟨b, hb, hdom⟩ := ih hne' (fun y hy => hs y (Finset.mem_insert_of_mem hy))
      have hb' := hs b (Finset.mem_insert_of_mem hb)
      rcases targets_on_same_orbit_comparable ha hb' with hab | hba
      · refine ⟨b, Finset.mem_insert_of_mem hb, ?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hab
        · exact hdom y hy
      · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact ⟨0, rfl⟩
        · exact exit_reaches_trans (hdom y hy) hba
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp hne'
      subst s
      refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
      intro y hy
      have he : y = a := by simpa using hy
      subst y
      exact ⟨0, rfl⟩

/-- Two starts share an exit candidate if they both visit some candidate. -/
def sharesExitCandidate (X H x y : ℕ) : Prop :=
  ∃ z, ExitCandidate X H z ∧ reachesTarget z x ∧ reachesTarget z y

/-- For a fixed start that visits a candidate, its common-candidate partners
are exactly the predecessors of one candidate on its orbit. -/
theorem exists_representative_of_sharedExit {X H x : ℕ}
    (hx : ∃ z, ExitCandidate X H z ∧ reachesTarget z x) :
    ∃ z, ExitCandidate X H z ∧ reachesTarget z x ∧
      ∀ y, sharesExitCandidate X H x y ↔ reachesTarget z y := by
  classical
  let s := (Finset.range (X + 1)).filter (fun z => ExitCandidate X H z ∧ reachesTarget z x)
  have hmem (z : ℕ) : z ∈ s ↔ ExitCandidate X H z ∧ reachesTarget z x := by
    constructor
    · intro hz
      exact (Finset.mem_filter.mp hz).2
    · rintro ⟨hz, hxz⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hz.1), hz, hxz⟩
  have hne : s.Nonempty := by
    obtain ⟨z, hz⟩ := hx
    exact ⟨z, (hmem z).2 hz⟩
  obtain ⟨z, hz, hdom⟩ :=
    exists_dominating_reached_target s x hne (fun y hy => ((hmem y).1 hy).2)
  obtain ⟨hzc, hzx⟩ := (hmem z).1 hz
  refine ⟨z, hzc, hzx, ?_⟩
  intro y
  constructor
  · rintro ⟨w, hwc, hwx, hwy⟩
    exact exit_reaches_trans hwy (hdom w ((hmem w).2 ⟨hwc, hwx⟩))
  · exact fun hy => ⟨z, hzc, hzx, hy⟩

/-- The common-candidate probability for two independent uniform starts in `[1,N]`. -/
noncomputable def sharedExitFraction (X H N : ℕ) : ℝ :=
  (∑ i ∈ Finset.range N, positiveStartsFraction (sharesExitCandidate X H (i + 1)) N) / N

/-- Any one candidate gives a square lower bound on the common-candidate fraction. -/
theorem predecessorFraction_sq_le_sharedExitFraction {X H z : ℕ}
    (hz : ExitCandidate X H z) (N : ℕ) :
    predecessorFraction z N ^ 2 ≤ sharedExitFraction X H N := by
  classical
  let s := (Finset.range N).filter (fun i => reachesTarget z (i + 1))
  have hcard : predecessorFraction z N = (s.card : ℝ) / (N : ℝ) := rfl
  have hsum : (s.card : ℝ) * predecessorFraction z N ≤
      ∑ i ∈ Finset.range N, positiveStartsFraction (sharesExitCandidate X H (i + 1)) N := by
    calc
      _ = ∑ _i ∈ s, predecessorFraction z N := by simp
      _ ≤ ∑ i ∈ s, positiveStartsFraction (sharesExitCandidate X H (i + 1)) N := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        exact positiveStartsFraction_mono (fun y hy => ⟨z, hz, hi', hy⟩) N
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro i _ _
        unfold positiveStartsFraction
        positivity
  calc
    predecessorFraction z N ^ 2 = predecessorFraction z N * ((s.card : ℝ) / (N : ℝ)) := by
      rw [← hcard, pow_two]
    _ = ((s.card : ℝ) * predecessorFraction z N) / (N : ℝ) := by
      rw [← mul_div_assoc, mul_comm (predecessorFraction z N)]
    _ ≤ sharedExitFraction X H N := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg N)

/-- An upper bound on every candidate's predecessor fraction bounds the
common-candidate probability by the same number. -/
theorem sharedExitFraction_le_of_predecessorFraction_le {X H N : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ z, ExitCandidate X H z → predecessorFraction z N ≤ M) :
    sharedExitFraction X H N ≤ M := by
  have hrow (i : ℕ) : positiveStartsFraction (sharesExitCandidate X H (i + 1)) N ≤ M := by
    by_cases hi : ∃ z, ExitCandidate X H z ∧ reachesTarget z (i + 1)
    · obtain ⟨z, hz, _, he⟩ := exists_representative_of_sharedExit hi
      have hp : sharesExitCandidate X H (i + 1) = reachesTarget z :=
        funext fun y => propext (he y)
      rw [hp]
      exact h z hz
    · have hp : sharesExitCandidate X H (i + 1) = (fun _ => False) := by
        funext y
        apply propext
        exact ⟨fun ⟨z, hz, hix, _⟩ => hi ⟨z, hz, hix⟩, False.elim⟩
      simpa [hp, positiveStartsFraction] using hM
  by_cases hN : N = 0
  · simpa [sharedExitFraction, hN] using hM
  · have hpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    apply (div_le_iff₀ hpos).2
    have hsum := Finset.sum_le_sum (s := Finset.range N) (fun i _ => hrow i)
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm M] using hsum

/-- A vanishing probability of sharing a finite exit candidate, along cofinal
height and source cutoffs, suffices to rule out every divergent orbit. -/
theorem noDivergentOrbit_of_smallSharedExitFractions
    (hpred : PositiveUnitPredecessorMass) (H : ℕ → ℕ)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ R N₀ : ℕ, ∃ X ≥ R, ∃ N ≥ N₀,
      sharedExitFraction X (H X) N < ε) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_smallExitPredecessorFractions hpred H
  intro δ hδ R N₀
  obtain ⟨X, hX, N, hN, hMass⟩ := hsmall (δ ^ 2) (by positivity) R N₀
  refine ⟨X, hX, N, hN, fun z hz => ?_⟩
  by_contra! hge
  have hp := predecessorFraction_sq_le_sharedExitFraction hz N
  have hsq : δ ^ 2 ≤ predecessorFraction z N ^ 2 := by
    simpa only [pow_two] using mul_self_le_mul_self hδ.le hge
  exact (not_lt_of_ge (hsq.trans hp)) hMass

#print axioms exists_representative_of_sharedExit
#print axioms predecessorFraction_sq_le_sharedExitFraction
#print axioms sharedExitFraction_le_of_predecessorFraction_le
#print axioms noDivergentOrbit_of_smallSharedExitFractions

end CollatzConjecture
