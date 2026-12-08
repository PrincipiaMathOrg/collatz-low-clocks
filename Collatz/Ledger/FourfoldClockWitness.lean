import Collatz.Ledger.FourfoldSideScarcity
import Collatz.Ledger.ShortcutCriticalEntryTail

/-! # Normalized clock witnesses for actual small visitors to alternate arms -/

namespace CollatzConjecture

open Function

/-- The entire fourfold predecessor arm at an exponent-one fork is visible
to shortcut iteration. Its even root cannot be an omitted ordinary state. -/
theorem shortcutReachesTarget_fourfold_iff {z u : ℕ} (hz : z % 3 = 2) :
    shortcutReachesTarget (4*z) u ↔ reachesTarget (4*z) u := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate k u
    exact ⟨i, hi.trans hk⟩
  · rintro ⟨i, hi⟩
    obtain ⟨k, hk⟩ := exists_shortcutIterate_eq_collatzIterate_of_mod_three_ne_one
      (n := u) (i := i) (by rw [hi]; omega)
    exact ⟨k, hk.trans hi⟩

private theorem shortcut_correction_bound_of_unbounded {n : ℕ} (hn : 0 < n)
    (h : HasUnboundedOrbit n) (k : ℕ) :
    (∑ i ∈ Finset.range k, shortcutLogCorrection (shortcutStep^[i] n)) ≤
      300 * (99 / 50 : ℝ)^10 := by
  have hb := shortcutCorrection_prefix_le_of_unbounded_of_dyadicLower (k := k) (a := 0) hn h
    (fun i _ => by
      obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate i n
      rw [pow_zero, ← hj]
      have hp := iterate_collatzStep_pos hn j
      omega)
  simpa only [pow_zero, mul_one] using hb

private theorem hasUnboundedOrbit_of_shortcut_hit {u z k : ℕ}
    (hk : shortcutStep^[k] u = z) (hz : HasUnboundedOrbit z) : HasUnboundedOrbit u := by
  intro B
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate k u
  obtain ⟨j, hj⟩ := hz B
  exact ⟨j+i, by rwa [iterate_add_apply, hi, hk]⟩

/-- Two paths to the same unbounded target compare starting size to the
difference of their normalized clock costs, including different odd depths. -/
theorem abs_shortcut_common_hit_clock_sub_log_ratio_le {b u z k l : ℕ}
    (hb : 0 < b) (hu : 0 < u) (hz : HasUnboundedOrbit z)
    (hOld : shortcutStep^[k] b = z) (hAlt : shortcutStep^[l] u = z) :
    |shortcutParityDrift k b - shortcutParityDrift l u - Real.log ((u : ℝ) / b)| ≤
      300 * (99 / 50 : ℝ)^10 := by
  have hOldLog := log_shortcutIterate_eq_parityDrift_add_correction hb k
  have hAltLog := log_shortcutIterate_eq_parityDrift_add_correction hu l
  rw [hOld] at hOldLog
  rw [hAlt] at hAltLog
  have hOldBound := shortcut_correction_bound_of_unbounded hb (hasUnboundedOrbit_of_shortcut_hit hOld hz) k
  have hAltBound := shortcut_correction_bound_of_unbounded hu (hasUnboundedOrbit_of_shortcut_hit hAlt hz) l
  have hOldNonneg : 0 ≤ ∑ i ∈ Finset.range k, shortcutLogCorrection (shortcutStep^[i] b) :=
    Finset.sum_nonneg (fun _ _ => shortcutLogCorrection_nonneg _)
  have hAltNonneg : 0 ≤ ∑ i ∈ Finset.range l, shortcutLogCorrection (shortcutStep^[i] u) :=
    Finset.sum_nonneg (fun _ _ => shortcutLogCorrection_nonneg _)
  rw [abs_le, Real.log_div (by exact_mod_cast hu.ne') (by exact_mod_cast hb.ne')]
  constructor <;> linarith only [hOldLog, hAltLog, hOldBound, hAltBound, hOldNonneg, hAltNonneg]

private theorem shortcut_step_double (v : ℕ) : shortcutStep (2*v) = v := by
  simp only [shortcutStep, ite_eq_left (even_two_mul v)]
  omega

private theorem log_le_of_fourfold_shortcut_clock {b u z k l : ℕ}
    (hb : 0 < b) (hu : 0 < u) (hz : HasUnboundedOrbit z)
    (hOld : shortcutStep^[k] b = z) (hAlt : shortcutStep^[l] u = 4*z) :
    Real.log (u : ℝ) ≤ (shortcutParityDrift k b - shortcutParityDrift (l+2) u) +
      (Real.log (b : ℝ) + 300 * (99 / 50 : ℝ)^10) := by
  have hEnd : shortcutStep^[l+2] u = z := by
    rw [Nat.add_comm l 2, iterate_add_apply, hAlt, show (2 : ℕ) = 1+1 by decide,
      iterate_add_apply, iterate_one, show 4*z = 2*(2*z) by omega,
      shortcut_step_double, shortcut_step_double]
  have hcomp := (abs_le.mp (abs_shortcut_common_hit_clock_sub_log_ratio_le hb hu hz hOld hEnd)).1
  rw [Real.log_div (by exact_mod_cast hu.ne') (by exact_mod_cast hb.ne')] at hcomp
  linarith only [hcomp]

/-- A legal path through `4z` with a sufficiently small normalized clock
excess gives an actual ordinary visitor below the cutoff, regardless of its odd depth. -/
theorem small_fourfold_visitor_of_shortcut_clock_bound {b u z k l M : ℕ}
    (hb : 0 < b) (hu : 0 < u) (hM : 0 < M) (hz : HasUnboundedOrbit z)
    (hOld : shortcutStep^[k] b = z) (hAlt : shortcutStep^[l] u = 4*z)
    (hClock : shortcutParityDrift k b - shortcutParityDrift (l+2) u ≤
      Real.log (M : ℝ) - Real.log (b : ℝ) - 300 * (99 / 50 : ℝ)^10) :
    u ≤ M ∧ reachesTarget (4*z) u := by
  have hcomp := log_le_of_fourfold_shortcut_clock hb hu hz hOld hAlt
  have hlog : Real.log (u : ℝ) ≤ Real.log (M : ℝ) := by linarith only [hcomp, hClock]
  have hsmall : u ≤ M := by
    by_contra! hlt
    have ht := Real.log_lt_log (by exact_mod_cast hM : (0 : ℝ) < M)
      (by exact_mod_cast hlt : (M : ℝ) < u)
    exact (not_lt_of_ge hlog) ht
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate l u
  exact ⟨hsmall, i, hi.trans hAlt⟩

/-- The whole-orbit minimum count turns sufficiently many genuine shortcut
clock witnesses into a conditional proof of `NoDivergentOrbit`. -/
theorem noDivergentOrbit_of_many_fourfold_shortcut_clock_witnesses
    (hArms : ∀ r : ℕ, 0 < r → HasUnboundedOrbit r →
      ∃ (M m : ℕ) (S : Finset ℕ), 0 < M ∧ 0 < m ∧ M < 2^(10*m) ∧
        (∀ i ∈ S, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r)) ∧
        (∀ i ∈ S, ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r)) ∧
        (7 * (243/32 : ℝ)^m + 1 + (2 : ℝ)^(10*m) * (3125/3456 : ℝ)^m < (S.card : ℝ)) ∧
        (∀ i ∈ S, ∃ (u k l : ℕ), 0 < u ∧ shortcutStep^[k] r = collatzStep^[i+2] r ∧
          shortcutStep^[l] u = 4 * collatzStep^[i+2] r ∧
          shortcutParityDrift k r - shortcutParityDrift (l+2) u ≤
            Real.log (M : ℝ) - Real.log (r : ℝ) - 300 * (99 / 50 : ℝ)^10)) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_many_low_fourfold_visitors
  intro r hr hescape
  obtain ⟨M, m, S, hMpos, hm, hM, hodd, hhigh, hcount, hWitness⟩ := hArms r hr hescape
  refine ⟨M, m, S, hm, hM, hodd, hhigh, hcount, ?_⟩
  intro i hi
  obtain ⟨u, k, l, hu, hOld, hAlt, hClock⟩ := hWitness i hi
  have h := small_fourfold_visitor_of_shortcut_clock_bound hr hu hMpos
    (hasUnboundedOrbit_iterate hescape (i+2)) hOld hAlt hClock
  exact ⟨u, h.1, h.2⟩

/-- All but the number of available minima among chosen genuine visitors
cost at least the log of the common cutoff in total. -/
theorem sum_log_fourfold_visitors_lower_bound {r M : ℕ} (hM : 0 < M) (hescape : HasUnboundedOrbit r)
    (S : Finset ℕ) (u : ℕ → ℕ)
    (hodd : ∀ i ∈ S, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r))
    (hhigh : ∀ i ∈ S, ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r))
    (hVisits : ∀ i ∈ S, 0 < u i ∧ reachesTarget (4*collatzStep^[i+2] r) (u i)) :
    ((S.card : ℝ) - (ordinaryOrbitMinimaUpTo M).card) * Real.log (M : ℝ) ≤
      ∑ i ∈ S, Real.log (u i : ℝ) := by
  let L := S.filter (fun i => u i ≤ M)
  let U := S.filter (fun i => ¬u i ≤ M)
  have hL : L.card ≤ (ordinaryOrbitMinimaUpTo M).card := by
    apply card_fourfold_arms_le_minima_of_low_visitors hescape L
    · exact fun i hi => hodd i (Finset.mem_filter.mp hi).1
    · exact fun i hi => hhigh i (Finset.mem_filter.mp hi).1
    · intro i hi
      obtain ⟨hiS, hiM⟩ := Finset.mem_filter.mp hi
      exact ⟨u i, hiM, (hVisits i hiS).2⟩
  have hpartition : (L.card : ℝ) + U.card = S.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := S) (fun i => u i ≤ M))
  have hU : (S.card : ℝ) - (ordinaryOrbitMinimaUpTo M).card ≤ U.card := by
    have hLR : (L.card : ℝ) ≤ (ordinaryOrbitMinimaUpTo M).card := Nat.cast_le.mpr hL
    linarith only [hpartition, hLR]
  have hMlog : 0 ≤ Real.log (M : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ M by omega)
  calc
    _ ≤ (U.card : ℝ) * Real.log (M : ℝ) := mul_le_mul_of_nonneg_right hU hMlog
    _ = ∑ _i ∈ U, Real.log (M : ℝ) := by simp
    _ ≤ ∑ i ∈ U, Real.log (u i : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hgt : M < u i := Nat.lt_of_not_ge (Finset.mem_filter.mp hi).2
      exact Real.log_le_log (by exact_mod_cast hM) (by exact_mod_cast hgt.le)
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro i hi _
      apply Real.log_nonneg
      have hp := (hVisits i hi).1
      exact_mod_cast (show 1 ≤ u i by omega)

/-- The sum of actual alternate clock costs obeys the same lower bound,
with one fixed log-origin and correction allowance per arm. -/
theorem sum_fourfold_shortcut_clock_cost_lower_bound {r M : ℕ} (hr : 0 < r) (hM : 0 < M)
    (hescape : HasUnboundedOrbit r) (S : Finset ℕ) (u k l : ℕ → ℕ)
    (hodd : ∀ i ∈ S, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r))
    (hhigh : ∀ i ∈ S, ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r))
    (hWitness : ∀ i ∈ S, 0 < u i ∧ shortcutStep^[k i] r = collatzStep^[i+2] r ∧
      shortcutStep^[l i] (u i) = 4 * collatzStep^[i+2] r) :
    ((S.card : ℝ) - (ordinaryOrbitMinimaUpTo M).card) * Real.log (M : ℝ) -
      (S.card : ℝ) * (Real.log (r : ℝ) + 300 * (99 / 50 : ℝ)^10) ≤
      ∑ i ∈ S, (shortcutParityDrift (k i) r - shortcutParityDrift (l i+2) (u i)) := by
  have hlog := sum_log_fourfold_visitors_lower_bound hM hescape S u hodd hhigh (fun i hi => by
    obtain ⟨hu, _, hAlt⟩ := hWitness i hi
    obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate (l i) (u i)
    exact ⟨hu, j, hj.trans hAlt⟩)
  have hcost := Finset.sum_le_sum (fun i hi => by
    obtain ⟨hu, hOld, hAlt⟩ := hWitness i hi
    exact log_le_of_fourfold_shortcut_clock hr hu (hasUnboundedOrbit_iterate hescape (i+2)) hOld hAlt)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hcost
  linarith only [hlog, hcost]

/-- An upper estimate on the sum of costs suffices for no divergence.
It permits individual expensive arms and uses the explicit parity budget. -/
theorem noDivergentOrbit_of_small_total_fourfold_shortcut_clock_cost
    (hArms : ∀ r : ℕ, 0 < r → HasUnboundedOrbit r →
      ∃ (M m : ℕ) (S : Finset ℕ) (u k l : ℕ → ℕ), 0 < M ∧ 0 < m ∧ M < 2^(10*m) ∧
        (∀ i ∈ S, Odd (collatzStep^[i] r) ∧ Odd (collatzStep^[i+2] r)) ∧
        (∀ i ∈ S, ∀ t, M < collatzStep^[t] (collatzStep^[i+2] r)) ∧
        (∀ i ∈ S, 0 < u i ∧ shortcutStep^[k i] r = collatzStep^[i+2] r ∧
          shortcutStep^[l i] (u i) = 4 * collatzStep^[i+2] r) ∧
        ((∑ i ∈ S, (shortcutParityDrift (k i) r - shortcutParityDrift (l i+2) (u i))) <
          ((S.card : ℝ) - (7 * (243/32 : ℝ)^m + 1 + (2 : ℝ)^(10*m) * (3125/3456 : ℝ)^m)) *
            Real.log (M : ℝ) - (S.card : ℝ) * (Real.log (r : ℝ) + 300 * (99 / 50 : ℝ)^10))) :
    NoDivergentOrbit := by
  intro r hr
  by_contra! hescape
  obtain ⟨M, m, S, u, k, l, hM, hm, hMdyadic, hodd, hhigh, hWitness, hsmall⟩ := hArms r hr hescape
  have hbound := sum_fourfold_shortcut_clock_cost_lower_bound hr hM hescape S u k l hodd hhigh hWitness
  have hlog : 0 ≤ Real.log (M : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (show 1 ≤ M by omega)
  have hmin := card_ordinaryOrbitMinimaUpTo_le_parity_tail hm hMdyadic
  have hmul := mul_le_mul_of_nonneg_right (sub_le_sub_left hmin (S.card : ℝ)) hlog
  linarith only [hsmall, hbound, hmul]

end CollatzConjecture
