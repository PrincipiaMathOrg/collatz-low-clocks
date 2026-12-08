import Collatz.Ledger.BasinDensityBridge
import Collatz.Ledger.HarmonicAnnuli
import Collatz.Ledger.HarmonicLimit
import Collatz.Ledger.PhaseCorrection

/-!
# From the stopped harmonic bound to Collatz

A counterexample gives a positive lower bound on the mean of the phase mark
under the stated predecessor-mass hypothesis. The signed harmonic bound
forces its mean to be nonpositive.
-/

namespace CollatzConjecture

open Filter
open scoped Topology

/-- The ordinary average over the positive starts at most the cutoff. -/
noncomputable def phaseMarkAverage (p : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, basinPhaseMark p n) / (N : ℝ)

/-- The contribution of the two-mod-three class to the ordinary average. -/
noncomputable def phaseMarkResidueTwoAverage (p : ℝ) (N : ℕ) : ℝ :=
  (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 3 = 2), basinPhaseMark p n) / (N : ℝ)

theorem mul_badStartFraction_le_phaseMarkAverage {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (N : ℕ) :
    p * badStartFraction N ≤ phaseMarkAverage p N := by
  classical
  have hshift : (∑ j ∈ Finset.range N, basinPhaseMark p (j + 1)) =
      ∑ n ∈ Finset.Icc 1 N, basinPhaseMark p n := by
    apply Finset.sum_bij (fun j _ => j + 1)
    · intro j hj
      have hj' := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr (by omega)
    · intro i _ j _ hij
      omega
    · intro n hn
      have hn' := Finset.mem_Icc.mp hn
      exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _
      rfl
  letI : DecidablePred (fun j : ℕ => ¬ReachesOne (j + 1)) :=
    fun _ => Classical.propDecidable _
  let bad := (Finset.range N).filter fun j => ¬ReachesOne (j + 1)
  have hconst : ∑ j ∈ bad, basinPhaseMark p (j + 1) = (bad.card : ℝ) * p := by
    calc
      _ = ∑ _j ∈ bad, p := by
        apply Finset.sum_congr rfl
        intro j hj
        apply basinPhaseMark_eq_of_not_reaches
        exact fun h => (Finset.mem_filter.mp hj).2 ((reachesOne_iff_shortcut _).2 h)
      _ = _ := by simp
  have hsum : (bad.card : ℝ) * p ≤ ∑ n ∈ Finset.Icc 1 N, basinPhaseMark p n := by
    rw [← hconst, ← hshift]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
      basinPhaseMark_nonneg hp₀ hp₁ (j + 1)
  have hb : badStartFraction N = (bad.card : ℝ) / (N : ℝ) := rfl
  rw [hb, ← mul_div_assoc, mul_comm p]
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg N)

/-- Under the explicit analytic inputs, the stopped bound rules out any bad start. -/
theorem collatz_of_phase_harmonic_bound {p μ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hpred : PositiveUnitPredecessorMass)
    (hmean : Tendsto (phaseMarkAverage p) atTop (𝓝 μ))
    (hleft : Tendsto (fun N : ℕ => harmonicSum (basinPhaseMark p) N -
      harmonicSum (basinPhaseMark p) (N / 2)) atTop (𝓝 (μ * Real.log 2)))
    (hright : Tendsto (fun N : ℕ =>
      harmonicResidueTwoSum (basinPhaseMark p) ((3 * N + 1) / 2) -
        harmonicResidueTwoSum (basinPhaseMark p) N)
      atTop (𝓝 ((μ / 3) * Real.log (3 / 2))))
    (hsign : ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      harmonicResidueBalance (basinPhaseMark p) N ≤ ε)
    (n : ℕ) (hn : 0 < n) : ∃ m, collatzStep^[m] n = 1 := by
  have hμ := mean_nonpos_of_harmonicResidueBalance hleft hright hsign
  by_contra hbad
  obtain ⟨δ, hδ, N₀, hlower⟩ := badStartFraction_eventually_lower_bound hpred hn hbad
  have habove : ∀ᶠ N : ℕ in atTop, p * δ ≤ phaseMarkAverage p N := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    exact (mul_le_mul_of_nonneg_left (hlower N hN) hp₀.le).trans
      (mul_badStartFraction_le_phaseMarkAverage hp₀.le hp₁ N)
  have hbelow : ∀ᶠ N : ℕ in atTop, phaseMarkAverage p N < p * δ :=
    (tendsto_order.1 hmean).2 _ (hμ.trans_lt (mul_pos hp₀ hδ))
  obtain ⟨N, hNlo, hNhi⟩ := (habove.and hbelow).exists
  exact (not_lt_of_ge hNlo) hNhi

/-- The two ordinary means suffice for the analytic inputs about harmonic annuli. -/
theorem collatz_of_phase_harmonic_bound_of_cesaro {p μ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hpred : PositiveUnitPredecessorMass)
    (hmean : Tendsto (phaseMarkAverage p) atTop (𝓝 μ))
    (hresidue : Tendsto (phaseMarkResidueTwoAverage p) atTop (𝓝 (μ / 3)))
    (hsign : ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      harmonicResidueBalance (basinPhaseMark p) N ≤ ε)
    (n : ℕ) (hn : 0 < n) : ∃ m, collatzStep^[m] n = 1 :=
  collatz_of_phase_harmonic_bound hp₀ hp₁ hpred hmean
    (tendsto_harmonicSum_sub_half_of_cesaro hmean)
    (tendsto_harmonicResidueTwoSum_shortcut_annulus_of_cesaro hresidue) hsign n hn

/-- The signed balance with the residue contrast expressed on odd starts. -/
noncomputable def harmonicOddResidueBalance (F : ℕ → ℝ) (N : ℕ) : ℝ :=
  (2 / 3 : ℝ) * harmonicOddResidueDifference F N + (2 / 3 : ℝ) * harmonicStepDefect F N +
    harmonicOddCorrection F ((3 * N + 1) / 2)

/-- A vanishing mean for the class-one versus class-zero contrast removes the boundary annulus. -/
theorem collatz_of_phase_odd_harmonic_bound {p μ : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    (hpred : PositiveUnitPredecessorMass)
    (hmean : Tendsto (phaseMarkAverage p) atTop (𝓝 μ))
    (hresidue : Tendsto (phaseMarkResidueTwoAverage p) atTop (𝓝 (μ / 3)))
    (hcontrast : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.Icc 1 N, modThreeContrast 1 n * basinPhaseMark p n) / (N : ℝ))
      atTop (𝓝 0))
    (hsign : ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      harmonicOddResidueBalance (basinPhaseMark p) N ≤ ε)
    (n : ℕ) (hn : 0 < n) : ∃ m, collatzStep^[m] n = 1 := by
  apply collatz_of_phase_harmonic_bound_of_cesaro hp₀ hp₁ hpred hmean hresidue _ n hn
  let G : ℕ → ℝ := fun j => modThreeContrast 1 j * basinPhaseMark p j
  have ht : Tendsto (fun N : ℕ => harmonicSum G N - harmonicSum G (N / 2)) atTop (𝓝 0) := by
    simpa only [zero_mul, G] using tendsto_harmonicSum_sub_half_of_cesaro hcontrast
  intro ε hε
  have hlo : ∀ᶠ N : ℕ in atTop, -ε < harmonicSum G N - harmonicSum G (N / 2) :=
    (tendsto_order.1 ht).1 _ (by linarith)
  filter_upwards [hsign (ε / 2) (by linarith), hlo] with N hup hlow
  unfold harmonicResidueBalance
  rw [harmonicResidueContrast_eq_odd_sub_annulus (basinPhaseMark_double p)]
  unfold harmonicOddResidueBalance at hup
  dsimp only [G] at hlow
  linarith

#print axioms mul_badStartFraction_le_phaseMarkAverage
#print axioms collatz_of_phase_harmonic_bound
#print axioms collatz_of_phase_harmonic_bound_of_cesaro
#print axioms collatz_of_phase_odd_harmonic_bound

end CollatzConjecture
