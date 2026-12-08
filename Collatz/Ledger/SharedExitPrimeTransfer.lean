import Collatz.Ledger.ExitSharedMass
import Collatz.Ledger.MazurPredecessorDensity
import Collatz.Ledger.ShortcutCriticalFork

/-! The finite comparison needed to sample a shared exit on a prime population.
The analytic estimate comparing the two one-start laws is an explicit hypothesis. -/

namespace CollatzConjecture.SharedExitPrime

open Finset Function

/-- A row of the shared-exit event is invariant above the height cutoff.
The exit test uses ordinary Collatz time, but its candidate is odd and
therefore cannot be skipped by the shortcut map. -/
theorem sharedExit_step_iff {X H x y : ℕ} (hy : X < y) :
    sharesExitCandidate X H x (shortcutStep y) ↔ sharesExitCandidate X H x y := by
  have hreach {z : ℕ} (hz : ExitCandidate X H z) :
      reachesTarget z (shortcutStep y) ↔ reachesTarget z y := by
    have hodd : Odd z := Nat.odd_iff.mpr (by have hz4 := hz.2.1; omega)
    rw [← shortcutReachesTarget_iff_reachesTarget_of_odd hodd,
      ← shortcutReachesTarget_iff_reachesTarget_of_odd hodd]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t + 1, by rwa [iterate_succ_apply]⟩
    · rintro ⟨t, ht⟩
      cases t with
      | zero =>
        have he : y = z := by simpa using ht
        exact (not_lt_of_ge (by simpa [he] using hz.1) hy).elim
      | succ t => exact ⟨t, by simpa only [iterate_succ_apply] using ht⟩
  constructor
  · rintro ⟨z, hz, hx, hy⟩
    exact ⟨z, hz, hx, (hreach hz).1 hy⟩
  · rintro ⟨z, hz, hx, hy⟩
    exact ⟨z, hz, hx, (hreach hz).2 hy⟩

/-- The mass of the marked positive starts from 1 to N. The weights are
already divided by the total sample weight. -/
noncomputable def startMass (N : ℕ) (w : ℕ → ℝ) (P : ℕ → Prop) : ℝ := by
  classical
  exact ∑ i ∈ (range N).filter (fun i => P (i + 1)), w (i + 1)

/-- Independent samples with source weights w and v. -/
noncomputable def sharedMass (X H N : ℕ) (w v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range N, w (i + 1) * startMass N v (sharesExitCandidate X H (i + 1))

private theorem sharesExit_swap {X H x y : ℕ} :
    sharesExitCandidate X H x y ↔ sharesExitCandidate X H y x := by
  constructor <;> rintro ⟨z, hz, h₁, h₂⟩ <;> exact ⟨z, hz, h₂, h₁⟩

theorem sharedMass_swap (X H N : ℕ) (w v : ℕ → ℝ) :
    sharedMass X H N w v = sharedMass X H N v w := by
  classical
  simp only [sharedMass, startMass, sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [show sharesExitCandidate X H (j + 1) (i + 1) =
      sharesExitCandidate X H (i + 1) (j + 1) from propext sharesExit_swap]
  split_ifs <;> ring

private theorem sharedMass_abs_replace {X H N : ℕ} {u w v : ℕ → ℝ} {ε : ℝ}
    (hu : ∀ i ∈ range N, 0 ≤ u (i + 1)) (ht : ∑ i ∈ range N, u (i + 1) = 1)
    (hcompare : ∀ P : ℕ → Prop, (∀ n > X, P (shortcutStep n) ↔ P n) →
      |startMass N w P - startMass N v P| ≤ ε) :
    |sharedMass X H N u w - sharedMass X H N u v| ≤ ε := by
  let d (i : ℕ) := startMass N w (sharesExitCandidate X H (i + 1)) -
    startMass N v (sharesExitCandidate X H (i + 1))
  calc
    _ = |∑ i ∈ range N, u (i + 1) * d i| := by
      simp only [sharedMass, d, mul_sub, sum_sub_distrib]
    _ ≤ ∑ i ∈ range N, |u (i + 1) * d i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range N, u (i + 1) * ε := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_of_nonneg (hu i hi)]
      exact mul_le_mul_of_nonneg_left
        (hcompare _ (fun n hn => sharedExit_step_iff hn)) (hu i hi)
    _ = ε := by rw [← sum_mul, ht, one_mul]

/-- A uniform comparison on one-start indicators invariant above X gives a
two-start comparison with twice the error. The cutoff and the exit horizon may
appear in the indicator. The lemma makes no arithmetic assumption on the weights. -/
theorem sharedMass_abs_sub_le {X H N : ℕ} {w v : ℕ → ℝ} {ε : ℝ}
    (hw : ∀ i ∈ range N, 0 ≤ w (i + 1)) (htw : ∑ i ∈ range N, w (i + 1) = 1)
    (hv : ∀ i ∈ range N, 0 ≤ v (i + 1)) (htv : ∑ i ∈ range N, v (i + 1) = 1)
    (hcompare : ∀ P : ℕ → Prop, (∀ n > X, P (shortcutStep n) ↔ P n) →
      |startMass N w P - startMass N v P| ≤ ε) :
    |sharedMass X H N w w - sharedMass X H N v v| ≤ 2 * ε := by
  have h₁ := sharedMass_abs_replace (H := H) hw htw hcompare
  have h₂ := sharedMass_abs_replace (H := H) hv htv hcompare
  rw [sharedMass_swap X H N v w] at h₂
  calc
    _ ≤ |sharedMass X H N w w - sharedMass X H N w v| +
          |sharedMass X H N w v - sharedMass X H N v v| := abs_sub_le _ _ _
    _ ≤ 2 * ε := by linarith

noncomputable def uniformStartWeight (N : ℕ) : ℝ := 1 / (N : ℝ)

private theorem uniformStartWeight_sum {N : ℕ} (hN : 0 < N) :
    ∑ i ∈ range N, (fun _ : ℕ => uniformStartWeight N) (i + 1) = 1 := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [uniformStartWeight, div_eq_mul_inv, nsmul_eq_mul, hn]

theorem startMass_uniform (N : ℕ) (P : ℕ → Prop) :
    startMass N (fun _ => uniformStartWeight N) P = positiveStartsFraction P N := by
  classical
  simp [startMass, uniformStartWeight, positiveStartsFraction, nsmul_eq_mul, div_eq_mul_inv]

theorem sharedMass_uniform (X H N : ℕ) :
    sharedMass X H N (fun _ => uniformStartWeight N) (fun _ => uniformStartWeight N) =
      sharedExitFraction X H N := by
  rw [sharedMass, sharedExitFraction, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [startMass_uniform, uniformStartWeight, one_div, mul_comm]

/-- Uniform weights on the primes up to the source cutoff. -/
noncomputable def primeStartWeight (N n : ℕ) : ℝ :=
  if n.Prime then 1 / (((range N).filter fun i => (i + 1).Prime).card : ℝ) else 0

theorem primeStartWeight_nonneg (N n : ℕ) : 0 ≤ primeStartWeight N n := by
  unfold primeStartWeight
  split_ifs <;> positivity

theorem primeStartWeight_sum {N : ℕ} (hN : 2 ≤ N) :
    ∑ i ∈ range N, primeStartWeight N (i + 1) = 1 := by
  let s := (range N).filter fun i => (i + 1).Prime
  have hmem : 1 ∈ s := by
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), by decide⟩
  have hcard : (s.card : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.mpr (show s.Nonempty from ⟨1, hmem⟩)).ne'
  unfold primeStartWeight
  rw [← sum_filter]
  change (∑ _ ∈ s, (1 : ℝ) / s.card) = 1
  simp [div_eq_mul_inv, nsmul_eq_mul, hcard]

/-- For each fixed height, compare sufficiently large source samples.
The smallness hypothesis on the weighted samples is explicitly sequential. -/
theorem noDivergentOrbit_of_small_weighted_sharedExits
    (H : ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (hw : ∀ N i, i ∈ range N → 0 ≤ w N (i + 1))
    (ht : ∀ N, 2 ≤ N → ∑ i ∈ range N, w N (i + 1) = 1)
    (hcompare : ∀ X : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N₀, ∀ N ≥ N₀,
      ∀ P : ℕ → Prop, (∀ n > X, P (shortcutStep n) ↔ P n) →
      |startMass N (w N) P - positiveStartsFraction P N| ≤ ε)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ R : ℕ,
      ∃ X ≥ R, ∀ N₀ : ℕ, ∃ N ≥ N₀, sharedMass X (H X) N (w N) (w N) < ε) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_smallSharedExitFractions positiveUnitPredecessorMass_fromMazur H
  intro ε hε R N₀
  obtain ⟨X, hXR, hX⟩ := hsmall (ε / 4) (by positivity) R
  obtain ⟨M, hM⟩ := hcompare X (ε / 4) (by positivity)
  obtain ⟨N, hN, hlt⟩ := hX (max 2 (max M N₀))
  have hcompare' := hM N (by omega)
  have hdist := sharedMass_abs_sub_le (X := X) (H := H X)
    (v := fun _ => uniformStartWeight N) (fun i hi => hw N i hi)
    (ht N (by omega)) (fun _ _ => by change 0 ≤ (1 : ℝ) / (N : ℝ); positivity)
    (uniformStartWeight_sum (by omega : 0 < N))
    (fun P hP => by rw [startMass_uniform]; exact hcompare' P hP)
  rw [sharedMass_uniform] at hdist
  refine ⟨X, hXR, N, by omega, ?_⟩
  linarith [(abs_le.mp hdist).1]

#print axioms sharedExit_step_iff
#print axioms sharedMass_swap
#print axioms sharedMass_abs_sub_le
#print axioms startMass_uniform
#print axioms sharedMass_uniform
#print axioms primeStartWeight_nonneg
#print axioms primeStartWeight_sum
#print axioms noDivergentOrbit_of_small_weighted_sharedExits

end CollatzConjecture.SharedExitPrime
