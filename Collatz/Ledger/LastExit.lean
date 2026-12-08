import Collatz.Reduction
import Collatz.Ledger.BasinDensityBridge

/-! Last exits from a bounded interval. The weight and its smallness estimate are explicit
hypotheses of the conditional divergence criterion. -/

namespace CollatzConjecture

/-- A bound on states preceding a repeat also bounds the whole orbit. -/
theorem orbit_le_of_repeat {f : ℕ → ℕ} {a i j B : ℕ} (hij : i < j)
    (h : f^[i] a = f^[j] a) (hprefix : ∀ k < j, f^[k] a ≤ B) :
    ∀ m, f^[m] a ≤ B := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < j
    · exact hprefix m hm
    · have hjm : j ≤ m := Nat.le_of_not_gt hm
      have hreduced : f^[m] a = f^[m - j + i] a := by
        calc
          f^[m] a = f^[m - j] (f^[j] a) := by
            rw [← Function.iterate_add_apply, Nat.sub_add_cancel hjm]
          _ = f^[m - j] (f^[i] a) := by rw [h]
          _ = f^[m - j + i] a := by rw [Function.iterate_add_apply]
      rw [hreduced]
      exact ih _ (by omega)

/-- A repeated state bounds the entire orbit by the sum of its states before the repeat. -/
theorem orbit_bounded_of_repeat {f : ℕ → ℕ} {a i j : ℕ} (hij : i < j)
    (h : f^[i] a = f^[j] a) : ∃ B, ∀ m, f^[m] a ≤ B := by
  refine ⟨∑ k ∈ Finset.range j, f^[k] a, orbit_le_of_repeat hij h ?_⟩
  intro k hk
  exact Finset.single_le_sum (f := fun m => f^[m] a) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hk)

/-- An unbounded orbit has a final visit at or below each cutoff that contains its start. -/
theorem exists_last_visit_of_unbounded {f : ℕ → ℕ} {a X : ℕ} (ha : a ≤ X)
    (hunbounded : ∀ B, ∃ m, B < f^[m] a) :
    ∃ j, f^[j] a ≤ X ∧ ∀ k, j < k → X < f^[k] a := by
  classical
  have hinj : Function.Injective (fun i : ℕ => f^[i] a) := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · obtain ⟨B, hB⟩ := orbit_bounded_of_repeat hij h
      obtain ⟨m, hm⟩ := hunbounded B
      exact (Nat.not_lt_of_ge (hB m) hm).elim
    · exact hij
    · obtain ⟨B, hB⟩ := orbit_bounded_of_repeat hij h.symm
      obtain ⟨m, hm⟩ := hunbounded B
      exact (Nat.not_lt_of_ge (hB m) hm).elim
  let g : {i : ℕ // f^[i] a ≤ X} → Fin (X + 1) :=
    fun i => ⟨f^[i.1] a, Nat.lt_succ_of_le i.2⟩
  let _ : Finite {i : ℕ // f^[i] a ≤ X} := Finite.of_injective g (by
    intro i j hg
    exact Subtype.ext (hinj (congrArg Fin.val hg)))
  let s : Finset ℕ := (Set.toFinite {i : ℕ | f^[i] a ≤ X}).toFinset
  have hmem (i : ℕ) : i ∈ s ↔ f^[i] a ≤ X := by simp [s]
  have hne : s.Nonempty := ⟨0, (hmem 0).2 (by simpa using ha)⟩
  let j := s.max' hne
  refine ⟨j, (hmem j).1 (Finset.max'_mem s hne), ?_⟩
  intro k hk
  by_contra! hle
  exact (Nat.not_lt_of_ge (Finset.le_max' s k ((hmem k).2 hle))) hk

/-- Finite necessary tests for a departure to be a last exit. The clock here counts ordinary
Collatz steps, including the first odd step and its following halving. -/
def ExitCandidate (X H x : ℕ) : Prop :=
  x ≤ X ∧ x % 4 = 3 ∧ 2 * X < 3 * x + 1 ∧ ∀ k < H, X < collatzStep^[k + 1] x

/-- An escape lasting at least `max 3 H` steps must pass the `H`-step exit test. -/
theorem exitCandidate_of_finite_escape {X H x : ℕ} (hX : 0 < X) (hx : x ≤ X)
    (habove : ∀ k < max 3 H, X < collatzStep^[k + 1] x) : ExitCandidate X H x := by
  have hclock : 3 ≤ max 3 H := le_max_left _ _
  have he : ¬Even x := by
    intro h
    have hfirst : X < collatzStep x := by simpa using habove 0 (by omega)
    rw [collatzStep, ite_eq_left h] at hfirst
    omega
  have hmod2 : x % 2 ≠ 0 := fun h => he (Nat.even_iff.mpr h)
  have hfirst : collatzStep x = 3 * x + 1 := by simp [collatzStep, he]
  have hefirst : Even (3 * x + 1) := by
    rw [Nat.even_iff]
    omega
  have hsecond : collatzStep^[2] x = (3 * x + 1) / 2 := by
    rw [show 2 = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one, hfirst]
    simp [collatzStep, hefirst]
  have htwice : 2 * X < 3 * x + 1 := by
    have ht : X < collatzStep^[2] x := habove 1 (by omega)
    rw [hsecond] at ht
    omega
  have hmod4 : x % 4 = 3 := by
    by_contra h
    have hesecond : Even ((3 * x + 1) / 2) := by
      rw [Nat.even_iff]
      omega
    have hthird : X < collatzStep^[3] x := habove 2 (by omega)
    rw [show 3 = 2 + 1 from rfl, Function.iterate_succ_apply', hsecond, collatzStep,
      ite_eq_left hesecond] at hthird
    omega
  exact ⟨hx, hmod4, htwice, fun k hk => habove k (lt_of_lt_of_le hk (le_max_right _ _))⟩

/-- A last exit must be on the increasing odd branch and meet every finite future test. -/
theorem exitCandidate_of_lastExit {X x : ℕ} (hX : 0 < X) (hx : x ≤ X)
    (habove : ∀ k : ℕ, X < collatzStep^[k + 1] x) (H : ℕ) : ExitCandidate X H x :=
  exitCandidate_of_finite_escape hX hx (fun k _ => habove k)

/-- At any positive cutoff, boundedness of all starts at or below the cutoff is equivalent
to boundedness on the smaller set of finite exit candidates. -/
theorem boundedBelow_iff_exitCandidates {X : ℕ} (hX : 0 < X) (H : ℕ) :
    (∀ n ≤ X, ∃ B, ∀ m, collatzStep^[m] n ≤ B) ↔
      (∀ x, ExitCandidate X H x → ∃ B, ∀ m, collatzStep^[m] x ≤ B) := by
  constructor
  · intro h x hx
    exact h x hx.1
  · intro h n hn
    by_contra! hunbounded
    obtain ⟨j, hj, hlast⟩ := exists_last_visit_of_unbounded hn hunbounded
    have hcand : ExitCandidate X H (collatzStep^[j] n) := by
      apply exitCandidate_of_lastExit hX hj
      intro k
      rw [← Function.iterate_add_apply]
      exact hlast _ (by omega)
    obtain ⟨B, hB⟩ := h _ hcand
    obtain ⟨i, p, hp, hper⟩ := exists_periodic_of_bounded hB
    have hre : collatzStep^[p + i + j] n = collatzStep^[i + j] n := by
      simpa only [← Function.iterate_add_apply, Nat.add_assoc] using hper
    obtain ⟨B', hB'⟩ := orbit_bounded_of_repeat (by omega : i + j < p + i + j) hre.symm
    obtain ⟨m, hm⟩ := hunbounded B'
    exact (Nat.not_lt_of_ge (hB' m)) hm

/-- A monotone weight positive on every unbounded orbit rules out divergence if it becomes
uniformly small on the finite exit candidates along cutoffs tending to infinity. -/
theorem noDivergentOrbit_of_smallExitWeights (w : ℕ → ℝ) (H : ℕ → ℕ)
    (hmono : ∀ x, w x ≤ w (collatzStep x))
    (hpositive : ∀ n, 0 < n → (∀ B, ∃ m, B < collatzStep^[m] n) →
      ∃ i, 0 < w (collatzStep^[i] n))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ R : ℕ,
      ∃ X, R ≤ X ∧ ∀ x, ExitCandidate X (H X) x → w x < ε) : NoDivergentOrbit := by
  intro n hn
  by_contra! hunbounded
  obtain ⟨i, hi⟩ := hpositive n hn hunbounded
  obtain ⟨X, hXmax, hweight⟩ := hsmall (w (collatzStep^[i] n)) hi (max n (collatzStep^[i] n))
  have hX : n ≤ X := le_trans (le_max_left _ _) hXmax
  have hiX : collatzStep^[i] n ≤ X := le_trans (le_max_right _ _) hXmax
  obtain ⟨j, hj, hlast⟩ := exists_last_visit_of_unbounded hX hunbounded
  have hij : i ≤ j := by
    by_contra! hji
    exact (not_lt_of_ge hiX) (hlast i hji)
  have hcand : ExitCandidate X (H X) (collatzStep^[j] n) := by
    apply exitCandidate_of_lastExit (lt_of_lt_of_le hn hX) hj
    intro k
    rw [← Function.iterate_add_apply]
    exact hlast _ (by omega)
  have hle (x k : ℕ) : w x ≤ w (collatzStep^[k] x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans ih (hmono _)
  have hleij : w (collatzStep^[i] n) ≤ w (collatzStep^[j] n) := by
    simpa only [← Function.iterate_add_apply, Nat.sub_add_cancel hij] using
      hle (collatzStep^[i] n) (j - i)
  exact (not_lt_of_ge hleij) (hweight _ hcand)

/-- One unbounded orbit produces an exit candidate of uniformly positive predecessor
proportion at every sufficiently large height cutoff. -/
theorem exists_highPredecessorMass_lastExit (hpred : PositiveUnitPredecessorMass)
    {a : ℕ} (ha : 0 < a) (hUnbounded : ∀ B, ∃ m, B < collatzStep^[m] a) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ R N₀ : ℕ, ∀ X ≥ R, ∃ z : ℕ,
      (∀ H : ℕ, ExitCandidate X H z) ∧ ∀ N ≥ N₀, δ ≤ predecessorFraction z N := by
  obtain ⟨δ, hδ, J, N₀, hmass⟩ := late_predecessorFraction_uniform_lower_bound hpred ha
  refine ⟨δ, hδ, max a (collatzStep^[J] a), N₀, fun X hX => ?_⟩
  have haX : a ≤ X := (le_max_left _ _).trans hX
  have hJX : collatzStep^[J] a ≤ X := (le_max_right _ _).trans hX
  obtain ⟨j, hj, hlast⟩ := exists_last_visit_of_unbounded haX hUnbounded
  have hJ : J ≤ j := by
    by_contra! h
    exact (not_lt_of_ge hJX) (hlast J h)
  refine ⟨collatzStep^[j] a, ?_, hmass j hJ⟩
  intro H
  apply exitCandidate_of_lastExit (ha.trans_le haX) hj _ H
  intro k
  rw [← Function.iterate_add_apply]
  exact hlast _ (by omega)

/-- Small predecessor proportions on finite exit candidates at arbitrarily large
height and source cutoffs suffice to rule out every unbounded orbit. -/
theorem noDivergentOrbit_of_smallExitPredecessorFractions
    (hpred : PositiveUnitPredecessorMass) (H : ℕ → ℕ)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∀ R N₀ : ℕ, ∃ X ≥ R, ∃ N ≥ N₀,
      ∀ z, ExitCandidate X (H X) z → predecessorFraction z N < δ) :
    NoDivergentOrbit := by
  intro a ha
  by_contra! hUnbounded
  obtain ⟨δ, hδ, R, N₀, hexit⟩ := exists_highPredecessorMass_lastExit hpred ha hUnbounded
  obtain ⟨X, hX, N, hN, hlow⟩ := hsmall δ hδ R N₀
  obtain ⟨z, hExit, hz⟩ := hexit X hX
  exact (not_lt_of_ge (hz N hN)) (hlow z (hExit (H X)))

#print axioms exists_highPredecessorMass_lastExit
#print axioms noDivergentOrbit_of_smallExitPredecessorFractions

end CollatzConjecture
