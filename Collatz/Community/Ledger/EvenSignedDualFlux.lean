import Collatz.Ledger.ShortcutDualFlux

/-! # Removing global potential nonnegativity from outward-flux certificates
Only the weighted even boundary contributes to the inward flux. Its eventual
nonnegativity is enough; odd labels and finitely many early even labels are free.
The actual dual inequality and cofinal outward-flux estimate remain explicit.
-/

namespace CollatzConjecture.EvenSignedDualFlux

open Filter Finset
open scoped Topology

theorem inward_nonneg_of_even_shell (p φ : ℕ → ℝ) (R : ℕ)
    (hsign : ∀ y ∈ Ioc (R / 2) R, 0 ≤ p (2*y)*φ (2*y)) :
    0 ≤ shortcutDualInwardFlux p φ R := by
  rw [shortcutDualInwardFlux_eq_even_shell]
  exact sum_nonneg hsign

theorem reward_sum_le_outward_of_even_shell {p φ : ℕ → ℝ} {s : ℝ}
    (hnonneg : ∀ n, 0 ≤ p n)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hdual : ∀ n, 0 < n → 0 < p n →
      shortcutDualReward s n ≤ φ n - shortcutDualAdjoint φ n)
    (R : ℕ) (hsign : ∀ y ∈ Ioc (R / 2) R, 0 ≤ p (2*y)*φ (2*y)) :
    (∑ n ∈ Icc 1 R, p n*shortcutDualReward s n) ≤ shortcutDualOutwardFlux p φ R :=
  (shortcutDualReward_sum_le_netFlux hnonneg hp hdual R).trans
    (sub_le_self _ (inward_nonneg_of_even_shell p φ R hsign))

theorem inward_eventually_nonneg {p φ : ℕ → ℝ}
    (hsign : ∀ᶠ n : ℕ in atTop, 0 ≤ p (2*n)*φ (2*n)) :
    ∀ᶠ R : ℕ in atTop, 0 ≤ shortcutDualInwardFlux p φ R := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hsign
  filter_upwards [eventually_ge_atTop (2*N)] with R hR
  apply inward_nonneg_of_even_shell
  intro y hy
  apply hN y
  have hy' := mem_Ioc.mp hy
  omega

theorem contrast_nonpos_of_eventual_even {p φ : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hs : 1 < s)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hsign : ∀ᶠ n : ℕ in atTop, 0 ≤ p (2*n)*φ (2*n))
    (hdual : ∀ n, 0 < n → 0 < p n →
      shortcutDualReward s n ≤ φ n - shortcutDualAdjoint φ n)
    (hflux : ∀ ε : ℝ, 0 < ε → ∃ᶠ R in atTop, shortcutDualOutwardFlux p φ R ≤ ε) :
    stationaryDirichletContrast p s ≤ 0 := by
  apply stationaryDirichletContrast_nonpos_of_netFlux hbound hs hp hdual
  intro ε hε
  apply ((hflux ε hε).and_eventually (inward_eventually_nonneg hsign)).mono
  rintro R ⟨hOut,hIn⟩
  exact (sub_le_self _ hIn).trans hOut

/-- Same central conclusion and same dual/flux hypotheses, without a global
nonnegative potential. No sign condition is imposed at any odd label. -/
theorem noDivergentOrbit_of_eventual_even
    (hcert : ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
      (∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) →
      ∃ φ : ℕ → ℝ,
        (∀ᶠ n : ℕ in atTop, 0 ≤ p (2*n)*φ (2*n)) ∧
        (∀ n, 0 < n → 0 < p n →
          shortcutDualReward (3/2) n ≤ φ n - shortcutDualAdjoint φ n) ∧
        (∀ ε : ℝ, 0 < ε → ∃ᶠ R in atTop, shortcutDualOutwardFlux p φ R ≤ ε)) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_iff_stationaryDirichletContrast_threeHalves_nonpos.mpr
  intro p hbound hp
  obtain ⟨φ,hsign,hdual,hflux⟩ := hcert p hbound hp
  exact contrast_nonpos_of_eventual_even hbound (by norm_num) hp hsign hdual hflux

theorem eventual_even_of_finite_exceptions (p φ : ℕ → ℝ) (E : Finset ℕ)
    (hsign : ∀ n, n ∉ E → 0 ≤ p (2*n)*φ (2*n)) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ p (2*n)*φ (2*n) := by
  filter_upwards [eventually_ge_atTop (E.sup id + 1)] with n hn
  apply hsign n
  intro hm
  have hle : n ≤ E.sup id := Finset.le_sup (f := id) hm
  omega

theorem contrast_nonpos_of_finite_even_exceptions {p φ : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hs : 1 < s)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (E : Finset ℕ) (hsign : ∀ n, n ∉ E → 0 ≤ p (2*n)*φ (2*n))
    (hdual : ∀ n, 0 < n → 0 < p n →
      shortcutDualReward s n ≤ φ n - shortcutDualAdjoint φ n)
    (hflux : ∀ ε : ℝ, 0 < ε → ∃ᶠ R in atTop, shortcutDualOutwardFlux p φ R ≤ ε) :
    stationaryDirichletContrast p s ≤ 0 :=
  contrast_nonpos_of_eventual_even hbound hs hp
    (eventual_even_of_finite_exceptions p φ E hsign) hdual hflux

theorem noDivergentOrbit_of_finite_even_exceptions
    (hcert : ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
      (∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) →
      ∃ (φ : ℕ → ℝ) (E : Finset ℕ),
        (∀ n, n ∉ E → 0 ≤ p (2*n)*φ (2*n)) ∧
        (∀ n, 0 < n → 0 < p n →
          shortcutDualReward (3/2) n ≤ φ n - shortcutDualAdjoint φ n) ∧
        (∀ ε : ℝ, 0 < ε → ∃ᶠ R in atTop, shortcutDualOutwardFlux p φ R ≤ ε)) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_eventual_even
  intro p hbound hp
  obtain ⟨φ,E,hsign,hdual,hflux⟩ := hcert p hbound hp
  exact ⟨φ,eventual_even_of_finite_exceptions p φ E hsign,hdual,hflux⟩

theorem eventual_even_of_active_even {p φ : ℕ → ℝ}
    (hnonneg : ∀ n, 0 ≤ p n)
    (hsign : ∀ᶠ n : ℕ in atTop, 0 < p (2*n) → 0 ≤ φ (2*n)) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ p (2*n)*φ (2*n) := by
  filter_upwards [hsign] with n hn
  by_cases hz : p (2*n) = 0
  · simp [hz]
  · exact mul_nonneg (hnonneg _) (hn (lt_of_le_of_ne (hnonneg _) (Ne.symm hz)))

theorem contrast_nonpos_of_eventual_active_even {p φ : ℕ → ℝ} {s : ℝ}
    (hbound : ∀ n, 0 ≤ p n ∧ p n ≤ 1) (hs : 1 < s)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hsign : ∀ᶠ n : ℕ in atTop, 0 < p (2*n) → 0 ≤ φ (2*n))
    (hdual : ∀ n, 0 < n → 0 < p n →
      shortcutDualReward s n ≤ φ n - shortcutDualAdjoint φ n)
    (hflux : ∀ ε : ℝ, 0 < ε → ∃ᶠ R in atTop, shortcutDualOutwardFlux p φ R ≤ ε) :
    stationaryDirichletContrast p s ≤ 0 :=
  contrast_nonpos_of_eventual_even hbound hs hp
    (eventual_even_of_active_even (fun n => (hbound n).1) hsign) hdual hflux

theorem noDivergentOrbit_of_eventual_active_even
    (hcert : ∀ p : ℕ → ℝ, (∀ n, 0 ≤ p n ∧ p n ≤ 1) →
      (∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n)) →
      ∃ φ : ℕ → ℝ,
        (∀ᶠ n : ℕ in atTop, 0 < p (2*n) → 0 ≤ φ (2*n)) ∧
        (∀ n, 0 < n → 0 < p n →
          shortcutDualReward (3/2) n ≤ φ n - shortcutDualAdjoint φ n) ∧
        (∀ ε : ℝ, 0 < ε → ∃ᶠ R in atTop, shortcutDualOutwardFlux p φ R ≤ ε)) :
    NoDivergentOrbit := by
  apply noDivergentOrbit_of_eventual_even
  intro p hbound hp
  obtain ⟨φ,hsign,hdual,hflux⟩ := hcert p hbound hp
  exact ⟨φ,eventual_even_of_active_even (fun n => (hbound n).1) hsign,hdual,hflux⟩

/-- This is a strictness witness for the SIGN premise only. It does not claim
the remaining dual or outward-flux hypotheses and is not a divergent orbit. -/
theorem strict_sign_example (p : ℕ → ℝ) :
    ∃ φ : ℕ → ℝ, (∀ᶠ n : ℕ in atTop, 0 ≤ p (2*n)*φ (2*n)) ∧
      φ 2 < 0 ∧ ∀ n, Odd n → φ n < 0 := by
  let φ : ℕ → ℝ := fun n => if Even n ∧ n ≠ 2 then 0 else -1
  refine ⟨φ,?_,?_,?_⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have he : Even (2*n) := ⟨n,by omega⟩
    have hne : 2*n ≠ 2 := by omega
    simp [φ,he,hne]
  · norm_num [φ]
  · intro n hn
    have he : ¬ Even n := Nat.not_even_iff_odd.mpr hn
    simp [φ,he]

#print axioms contrast_nonpos_of_eventual_even
#print axioms noDivergentOrbit_of_eventual_even
#print axioms noDivergentOrbit_of_finite_even_exceptions
#print axioms strict_sign_example

end CollatzConjecture.EvenSignedDualFlux
