import Collatz.Community.Ledger.HV06GoodCutParameters

/-!
# HV06: actual descent at the first coefficient cut

Supporting consumer for the existing HV06/Last Exit good-source work.
The first coefficient crossing is itself a slope record; its actual offset
is at most half its clock. This gives an ACTUAL endpoint below S+T/2 for
every good original label, without a basin or target-word hypothesis.
The last theorem selects all parameters for every sufficiently large N.

The selected exceptional event has the independently proved uniform mass
cutoff. This file makes no intrinsic density, worldwide novelty, universal
convergence, moving-root mass or full-HV06 capacity claim, and creates no
route or native task.
-/

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

/-! Component: FiniteActualDescent -/

/-! # Actual height at the first population-coefficient cut

The first crossing is a prefix-slope record itself. Its affine offset has
the accepted linear record bound, so its actual endpoint is small without
any assumption that the source reaches one of the first-hit target roots.
No density or asymptotic claim is made in this finite consumer.
-/

namespace CollatzConjecture.HV06GoodCut

open Function Finset

/-- A first crossing below a fixed population threshold is itself a
prefix-minimum of the exact actual coefficient slope. -/
theorem first_crossing_record {n N K : ℕ} {S : ℝ}
    (hN : 0 < N)
    (hcross : (rawSlope n K : ℝ) * N < S)
    (hbefore : ∀ t < K, S ≤ (rawSlope n t : ℝ) * N) :
    AdaptiveRestart.Record K n := by
  apply (record_iff_prefix_min n K).mpr
  intro t ht
  rcases lt_or_eq_of_le ht with hlt | rfl
  · have hmul : (rawSlope n K : ℝ) * N ≤ (rawSlope n t : ℝ) * N :=
      hcross.le.trans (hbefore t hlt)
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have hle := (mul_le_mul_iff_left₀ hNR).mp hmul
    exact Rat.cast_le.mp hle
  · exact le_rfl

/-- The actual height at the first crossing is at most the population
coefficient prediction plus one half of the elapsed shortcut clock. -/
theorem actual_height_lt_of_first_crossing {n N K T : ℕ} {S : ℝ}
    (hN : 0 < N) (hn : n ≤ N) (hKT : K ≤ T)
    (hcross : (rawSlope n K : ℝ) * N < S)
    (hbefore : ∀ t < K, S ≤ (rawSlope n t : ℝ) * N) :
    (shortcutStep^[K] n : ℝ) < S + (T : ℝ) / 2 := by
  have hrecord := first_crossing_record hN hcross hbefore
  obtain ⟨e, _, he, hend⟩ := AdaptiveRestart.record_affine hrecord rfl
  rw [← rawSlope_cast n K] at hend
  have hpos : 0 ≤ (rawSlope n K : ℝ) := by exact_mod_cast (rawSlope_pos n K).le
  have hnR : (n : ℝ) ≤ N := by exact_mod_cast hn
  have hKT' : (K : ℝ) ≤ T := by exact_mod_cast hKT
  have hmul := mul_le_mul_of_nonneg_left hnR hpos
  nlinarith only [he, hend, hKT', hmul, hcross]

/-- Finite actual descent follows directly from the accepted good-source
cut, with all numerical premises displayed and no target-word premise. -/
theorem exists_actual_descent_of_good_source {N T H B n L : ℕ} {S : ℝ}
    (hn : n ≤ N) (hgood : n ∉ AdaptiveRestartParity.badSources N T H B)
    (hN : N ≤ 2 ^ L) (hT : 10 * (L + B + 1) ≤ T)
    (hH : 2 * B + 2 ≤ H) (hS1 : 1 ≤ S) (hSN : S ≤ N)
    (hS : (2 : ℝ) ^ H + T + 1 ≤ S) :
    ∃ K : ℕ, 0 < K ∧ K ≤ T ∧
      (shortcutStep^[K] n : ℝ) < S + (T : ℝ) / 2 := by
  obtain ⟨K, hK, hKT, _, hcross, hbefore, _⟩ :=
    exists_good_cut hn hgood hN hT hH hS1 hSN hS
  have hNposR : (0 : ℝ) < N := by linarith
  have hNpos : 0 < N := by exact_mod_cast hNposR
  exact ⟨K, hK, hKT, actual_height_lt_of_first_crossing hNpos hn hKT hcross hbefore⟩

/-- The zero-lift representation makes every good original label a good
source itself. Oddness and a canonical odd-core decomposition are unneeded. -/
theorem not_badSources_of_not_badPhysical {N E T H B κ x : ℕ}
    (hx : x ∈ Icc 1 N) (hgood : x ∉ badPhysical N E T H B κ) :
    x ∉ AdaptiveRestartParity.badSources N T H B := by
  classical
  intro hbad
  apply hgood
  refine mem_badPhysical.mpr ⟨hx, Or.inl ?_⟩
  simp only [AdaptiveRestartParity.dyadicBadSources, mem_filter]
  exact ⟨mem_Icc.mpr ⟨by omega, (mem_Icc.mp hx).2⟩, 0, by omega, x, hbad, by simp⟩

/-- Every original positive label outside the physical exceptional event
has the stated finite actual-height bound, with no word or basin hypothesis. -/
theorem physical_source_actual_descent {N E T H B L κ x : ℕ} {S : ℝ}
    (hx : x ∈ Icc 1 N) (hgood : x ∉ badPhysical N E T H B κ)
    (hN : N ≤ 2 ^ L) (hT : 10 * (L + B + 1) ≤ T)
    (hH : 2 * B + 2 ≤ H) (hS1 : 1 ≤ S) (hSN : S ≤ N)
    (hS : (2 : ℝ) ^ H + T + 1 ≤ S) :
    ∃ K : ℕ, 0 < K ∧ K ≤ T ∧
      (shortcutStep^[K] x : ℝ) < S + (T : ℝ) / 2 := by
  exact exists_actual_descent_of_good_source (mem_Icc.mp hx).2
    (not_badSources_of_not_badPhysical hx hgood) hN hT hH hS1 hSN hS

end CollatzConjecture.HV06GoodCut

/-! Component: SelectedActualDescent -/

namespace CollatzConjecture.HV06GoodCut

open Filter Finset Function

/-- All sufficiently large actual populations have the explicit height
drop outside the selected original-label exceptional set. No word, basin,
parity-law or numerical-budget hypothesis is supplied by the caller. -/
theorem eventually_selected_actual_descent :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ Icc 1 N, x ∉ selectedBadSources N →
      ∃ K : ℕ, 0 < K ∧ K ≤ numericT (errorIndex N) (populationLog N) ∧
        (shortcutStep^[K] x : ℝ) < (numericS (errorIndex N) : ℝ) +
          (numericT (errorIndex N) (populationLog N) : ℝ) / 2 := by
  filter_upwards [eventually_selected_numeric_budgets, eventually_ge_atTop 1]
    with N hbudget hN
  intro x hx hgood
  obtain ⟨_, _, hH, hS1, hSN, hres, _⟩ := hbudget
  apply physical_source_actual_descent hx hgood (populationLog_bracket hN).2 le_rfl hH
  · exact_mod_cast hS1
  · exact_mod_cast hSN
  · exact_mod_cast hres

end CollatzConjecture.HV06GoodCut
