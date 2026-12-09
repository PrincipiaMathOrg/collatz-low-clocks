import Collatz.Ledger.HarmonicShortcut

/-!
# The limiting harmonic residue balance

The annular limits are explicit inputs. Once they are known, the finite
shortcut identity turns the one-sided stopped estimate into a sign on
the natural mean.
-/

namespace CollatzConjecture

open Filter
open scoped Topology

/-- The signed harmonic discrepancy together with both finite corrections. -/
noncomputable def harmonicResidueBalance (F : ℕ → ℝ) (N : ℕ) : ℝ :=
  harmonicResidueContrast F N + (2 / 3 : ℝ) * harmonicStepDefect F N +
    harmonicOddCorrection F ((3 * N + 1) / 2)

theorem harmonicResidueBalance_tendsto_of_annuli {F : ℕ → ℝ} {μ : ℝ}
    (hleft : Tendsto (fun N : ℕ => harmonicSum F N - harmonicSum F (N / 2))
      atTop (𝓝 (μ * Real.log 2)))
    (hright : Tendsto (fun N : ℕ =>
      harmonicResidueTwoSum F ((3 * N + 1) / 2) - harmonicResidueTwoSum F N)
      atTop (𝓝 ((μ / 3) * Real.log (3 / 2)))) :
    Tendsto (harmonicResidueBalance F) atTop (𝓝 ((Real.log (4 / 3) / 3) * μ)) := by
  have hs : (fun N : ℕ =>
      (1 / 3 : ℝ) * (harmonicSum F N - harmonicSum F (N / 2)) -
      (harmonicResidueTwoSum F ((3 * N + 1) / 2) - harmonicResidueTwoSum F N)) =
      harmonicResidueBalance F :=
    funext (fun N => (harmonicResidueContrast_balance F N).symm)
  have hl : Real.log 2 - Real.log (3 / 2) = Real.log (4 / 3) := by
    rw [← Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 / 2 : ℝ) ≠ 0)]
    norm_num
  have ht : (1 / 3 : ℝ) * (μ * Real.log 2) - (μ / 3) * Real.log (3 / 2) =
      (Real.log (4 / 3) / 3) * μ := by
    rw [← hl]
    ring
  rw [← hs, ← ht]
  exact (hleft.const_mul (1 / 3 : ℝ)).sub hright

theorem harmonicResidueContrast_tendsto_of_annuli {F : ℕ → ℝ} {μ D Q : ℝ}
    (hleft : Tendsto (fun N : ℕ => harmonicSum F N - harmonicSum F (N / 2))
      atTop (𝓝 (μ * Real.log 2)))
    (hright : Tendsto (fun N : ℕ =>
      harmonicResidueTwoSum F ((3 * N + 1) / 2) - harmonicResidueTwoSum F N)
      atTop (𝓝 ((μ / 3) * Real.log (3 / 2))))
    (hdefect : Tendsto (harmonicStepDefect F) atTop (𝓝 D))
    (hcorrection : Tendsto (harmonicOddCorrection F) atTop (𝓝 Q)) :
    Tendsto (harmonicResidueContrast F) atTop
      (𝓝 ((Real.log (4 / 3) / 3) * μ - (2 / 3) * D - Q)) := by
  have hK : Tendsto (fun N : ℕ => (3 * N + 1) / 2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with N hn
    omega
  have he : (fun N : ℕ =>
      harmonicResidueBalance F N - (2 / 3 : ℝ) * harmonicStepDefect F N -
      harmonicOddCorrection F ((3 * N + 1) / 2)) = harmonicResidueContrast F := by
    ext N
    unfold harmonicResidueBalance
    ring
  rw [← he]
  exact ((harmonicResidueBalance_tendsto_of_annuli hleft hright).sub
    (hdefect.const_mul (2 / 3 : ℝ))).sub (hcorrection.comp hK)

/-- An eventual upper bound by every positive error forces a nonpositive mean. -/
theorem mean_nonpos_of_harmonicResidueBalance {F : ℕ → ℝ} {μ : ℝ}
    (hleft : Tendsto (fun N : ℕ => harmonicSum F N - harmonicSum F (N / 2))
      atTop (𝓝 (μ * Real.log 2)))
    (hright : Tendsto (fun N : ℕ =>
      harmonicResidueTwoSum F ((3 * N + 1) / 2) - harmonicResidueTwoSum F N)
      atTop (𝓝 ((μ / 3) * Real.log (3 / 2))))
    (hsign : ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, harmonicResidueBalance F N ≤ ε) :
    μ ≤ 0 := by
  have hlog : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  by_contra! hμ
  let L := (Real.log (4 / 3) / 3) * μ
  have hL : 0 < L := by dsimp [L]; positivity
  have ht : Tendsto (harmonicResidueBalance F) atTop (𝓝 L) :=
    harmonicResidueBalance_tendsto_of_annuli hleft hright
  have hhi : ∀ᶠ N : ℕ in atTop, L / 2 < harmonicResidueBalance F N :=
    (tendsto_order.1 ht).1 _ (by linarith)
  obtain ⟨N, hlo, hhi⟩ := ((hsign (L / 2) (by positivity)).and hhi).exists
  exact (not_lt_of_ge hlo) hhi

#print axioms harmonicResidueBalance_tendsto_of_annuli
#print axioms harmonicResidueContrast_tendsto_of_annuli
#print axioms mean_nonpos_of_harmonicResidueBalance

end CollatzConjecture
