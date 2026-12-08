import Collatz.Ledger.ShortcutCheckpointSafety

/-! # Removing certified repeats from the finite checkpoint count -/

namespace CollatzConjecture

open Finset Function
open scoped Classical

/-- Search for a repeated shortcut state within the inclusive time cap. -/
def shortcutRepeatCheck (a H : ℕ) : Bool :=
  (List.range H).any fun j =>
    (List.range (j + 1)).any fun i => decide (shortcutStep^[i] a = shortcutStep^[j + 1] a)

theorem shortcutRepeatCheck_spec (a H : ℕ) :
    shortcutRepeatCheck a H = true ↔
      ∃ i j, i < j ∧ j ≤ H ∧ shortcutStep^[i] a = shortcutStep^[j] a := by
  simp only [shortcutRepeatCheck, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, i, hi, he⟩
    exact ⟨i, j + 1, hi, by omega, he⟩
  · rintro ⟨i, j, hij, hj, he⟩
    refine ⟨j - 1, by omega, i, by omega, ?_⟩
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)]

/-- A timed hit with a known repeat certifies a repeat from any checkpoint.
When the checkpoint is after the supplied hit, its repeat cap need not grow. -/
theorem shortcutRepeatCheck_checkpoint_of_timedHit {n a s t B H : ℕ}
    (hhit : shortcutStep^[t] n = a) (hrep : shortcutRepeatCheck a B = true)
    (hclock : (t - s) + B ≤ H) :
    shortcutRepeatCheck (shortcutStep^[s] n) H = true := by
  obtain ⟨i, j, hij, hjB, he⟩ := (shortcutRepeatCheck_spec a B).1 hrep
  let u := i + t - s
  let p := j - i
  have hperiod : shortcutStep^[i + t] n = shortcutStep^[j + t] n := by
    simpa only [iterate_add_apply, hhit] using he
  have hstart : i + t ≤ u + s := by dsimp [u]; omega
  have hend : u + p ≤ H := by dsimp [u, p]; omega
  apply (shortcutRepeatCheck_spec _ _).2
  refine ⟨u, u + p, by dsimp [p]; omega, hend, ?_⟩
  rw [← iterate_add_apply, ← iterate_add_apply]
  calc
    shortcutStep^[u + s] n =
        shortcutStep^[u + s - (i + t)] (shortcutStep^[i + t] n) := by
      rw [← iterate_add_apply, Nat.sub_add_cancel hstart]
    _ = shortcutStep^[u + s - (i + t)] (shortcutStep^[j + t] n) := by rw [hperiod]
    _ = shortcutStep^[u + p + s] n := by
      rw [← iterate_add_apply]
      congr 1
      dsimp [p]
      omega

/-- A crossing or a high checkpoint is retained only when the repeat check fails. -/
def shortcutGuardedCheckpointFails (X s A H n : ℕ) : Bool :=
  let a := shortcutStep^[s] n
  !shortcutRepeatCheck a H &&
    decide (A ≤ a ∨ X ≤ shortcutPrefixMaximum a (X + 1))

def shortcutGuardedCheckpointFailureCount (X s A H : ℕ) : ℕ :=
  ((range X).filter (fun n => shortcutGuardedCheckpointFails X s A H n = true)).card

theorem shortcutGuardedCheckpointFails_eq_false_of_timedHit {X s A H n a t B : ℕ}
    (hhit : shortcutStep^[t] n = a) (hrep : shortcutRepeatCheck a B = true)
    (hclock : (t - s) + B ≤ H) : shortcutGuardedCheckpointFails X s A H n = false := by
  simp [shortcutGuardedCheckpointFails, shortcutRepeatCheck_checkpoint_of_timedHit hhit hrep hclock]

/-- Every unbounded start below the cutoff survives the finite repeat guard. -/
theorem unboundedOrbitFraction_mul_le_guardedCheckpointFailureCount {X : ℕ}
    (hX : 2 ≤ X) (s A H : ℕ) :
    unboundedOrbitFraction (X-1) * ((X-1 : ℕ) : ℝ) ≤
      shortcutGuardedCheckpointFailureCount X s A H := by
  let S := (range (X-1)).filter (fun j => HasUnboundedOrbit (j+1))
  have hXR : (0 : ℝ) < (X-1 : ℕ) := by exact_mod_cast (show 0 < X-1 by omega)
  have hcard : S.card ≤ shortcutGuardedCheckpointFailureCount X s A H := by
    unfold shortcutGuardedCheckpointFailureCount
    apply card_le_card_of_injOn (fun j => j+1)
    · intro j hj
      obtain ⟨hj, hu⟩ := mem_filter.mp hj
      have hjX : j+1 < X := by have := mem_range.mp hj; omega
      let a := shortcutStep^[s] (j+1)
      obtain ⟨t, ht⟩ := exists_collatzIterate_eq_shortcutIterate s (j+1)
      have ha : HasUnboundedOrbit a := by
        dsimp [a]
        rw [← ht]
        exact hasUnboundedOrbit_iterate hu t
      have hnone : shortcutRepeatCheck a H = false := by
        cases h : shortcutRepeatCheck a H with
        | false => rfl
        | true =>
          obtain ⟨i, j, hij, _, he⟩ := (shortcutRepeatCheck_spec a H).1 h
          exact (hij.ne ((injective_shortcutIterates_of_hasUnboundedOrbit ha) he)).elim
      have hhigh := shortcutPrefixMaximum_ge_of_hasUnboundedOrbit (by omega : 0 < X) ha
      exact mem_filter.mpr ⟨mem_range.mpr hjX, by
        change (!shortcutRepeatCheck a H && decide (A ≤ a ∨ X ≤ shortcutPrefixMaximum a (X+1))) =
          true
        simp [hnone, hhigh]⟩
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
  rw [show unboundedOrbitFraction (X-1) = (S.card : ℝ)/((X-1 : ℕ) : ℝ) from rfl,
    div_mul_cancel₀ _ hXR.ne']
  exact_mod_cast hcard

/-- Cofinal sublinearity of the repeat-guarded checkpoint tests excludes divergence. -/
theorem noDivergentOrbit_of_cofinal_small_guardedCheckpointFailureCount
    (hsmall : ∀ e : ℝ, 0 < e → ∀ N, ∃ X ≥ N, ∃ s A H,
      (shortcutGuardedCheckpointFailureCount X s A H : ℝ) ≤ e*(X : ℝ)) :
    NoDivergentOrbit := by
  intro n hn
  by_contra! hu
  obtain ⟨d,hd,N,hN⟩ :=
    unboundedOrbitFraction_eventually_lower_bound positiveUnitPredecessorMass_fromMazur hn hu
  obtain ⟨X,hX,s,A,H,hcount⟩ := hsmall (d/4) (by positivity) (max (N+1) 2)
  have hXge : 2 ≤ X := (le_max_right _ _).trans hX
  have hXN : N+1 ≤ X := (le_max_left _ _).trans hX
  have hXR : (0 : ℝ) < (X-1 : ℕ) := by exact_mod_cast (show 0 < X-1 by omega)
  have hX2 : (X : ℝ) ≤ 2*((X-1 : ℕ) : ℝ) := by exact_mod_cast (show X ≤ 2*(X-1) by omega)
  have hlo := mul_le_mul_of_nonneg_right (hN (X-1) (by omega)) hXR.le
  have hup := unboundedOrbitFraction_mul_le_guardedCheckpointFailureCount hXge s A H
  have hscale := mul_le_mul_of_nonneg_left hX2 (show 0 ≤ d/4 by positivity)
  have hpos := mul_pos hd hXR
  linarith only [hcount,hlo,hup,hscale,hpos]

#print axioms shortcutRepeatCheck_spec
#print axioms shortcutRepeatCheck_checkpoint_of_timedHit
#print axioms shortcutGuardedCheckpointFails_eq_false_of_timedHit
#print axioms unboundedOrbitFraction_mul_le_guardedCheckpointFailureCount
#print axioms noDivergentOrbit_of_cofinal_small_guardedCheckpointFailureCount

end CollatzConjecture
