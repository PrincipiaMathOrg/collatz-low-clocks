import Collatz.Community.Ledger.DyadicExitPotential
noncomputable section
open Finset
namespace CollatzConjecture.DyadicExitPotential

private theorem outgoing_odd {R n : ℕ}
    (hn : n ∈ (Icc 1 R).filter (fun k => R<shortcutStep k)) : Odd n := by
  obtain ⟨hh,ht⟩ := mem_filter.mp hn
  have hx := (mem_Icc.mp hh).2
  apply Nat.not_even_iff_odd.mp
  intro he
  rw [shortcutStep,ite_eq_left he] at ht
  omega

/-- The full sequence of cutoff observations determines every weighted odd value. -/
theorem odd_identifiable (p φ ψ : ℕ → ℝ)
    (hout : ∀ R,shortcutDualOutwardFlux p φ R=shortcutDualOutwardFlux p ψ R) :
    ∀ n, Odd n → p n*φ n=p n*ψ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ho
    let A := (Icc 1 n).filter (fun k => n<shortcutStep k)
    have hm : n∈A := by
      have hn := Nat.odd_iff.mp ho
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,?_⟩
      rw [shortcutStep,ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
      omega
    have he : (∑ k ∈ A.erase n, p k*φ k) = ∑ k ∈ A.erase n, p k*ψ k := by
      apply sum_congr rfl
      intro k hk
      obtain ⟨hne,hmem⟩ := mem_erase.mp hk
      have hl := (mem_Icc.mp (mem_filter.mp hmem).1).2
      exact ih k (by omega) (outgoing_odd hmem)
    have h := hout n
    change (∑ k ∈ A,p k*φ k) = ∑ k ∈ A,p k*ψ k at h
    linarith only [h,he,sum_erase_add A (fun k => p k*φ k) hm,
      sum_erase_add A (fun k => p k*ψ k) hm]

/-- Exact potentials and supersolutions with the same complete cutoff
observations have a pointwise ordering on every positive weighted label. -/
theorem maximal_exact {p φ ψ : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hout : ∀ R,shortcutDualOutwardFlux p φ R=shortcutDualOutwardFlux p ψ R)
    (hcost : ∀ n,0<n → p n*(ψ n-shortcutDualAdjoint ψ n) ≤
      p n*(φ n-shortcutDualAdjoint φ n)) :
    ∀ n,0<n → p n*φ n ≤ p n*ψ n := by
  have hodd := odd_identifiable p φ ψ hout
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases he : Even n
    · obtain ⟨y,hy⟩ := he
      have hyp : 0<y := by omega
      have hi := ih y (by omega) hyp
      have hc := hcost y hyp
      simp only [mul_sub, OddNegativeStationaryAdapter.stationary_weighted_adjoint hp] at hc
      have h2 : n=2*y := by omega
      rw [h2]
      by_cases hm : y%3=2
      · have ho : Odd ((2*y-1)/3) := Nat.odd_iff.mpr (by omega)
        simp only [ite_eq_left hm,hodd _ ho] at hc
        linarith
      · simp only [ite_eq_right hm,add_zero] at hc
        linarith
    · exact (hodd n (Nat.not_even_iff_odd.mp he)).le

theorem exact_identifiable {p φ ψ : ℕ → ℝ}
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hout : ∀ R,shortcutDualOutwardFlux p φ R=shortcutDualOutwardFlux p ψ R)
    (hcost : ∀ n,0<n → p n*(ψ n-shortcutDualAdjoint ψ n) =
      p n*(φ n-shortcutDualAdjoint φ n)) :
    ∀ n,0<n → p n*φ n = p n*ψ n := fun n hn => le_antisymm
      (maximal_exact hp hout (fun k hk => (hcost k hk).le) n hn)
      (maximal_exact hp (fun R => (hout R).symm) (fun k hk => (hcost k hk).ge) n hn)

theorem zero_outward_supersolution_le_ray (p φ W : ℕ → ℝ)
    (hp : ∀ n, p n = shortcutSurvival 1 n * p (shortcutStep n))
    (hout : ∀ R,shortcutDualOutwardFlux p φ R=0)
    (hdual : ∀ n,0<n → p n*W n ≤ p n*(φ n-shortcutDualAdjoint φ n)) :
    ∀ n,0<n → p n*φ n ≤ p n*ray W n := by
  apply maximal_exact hp (fun R => (hout R).trans (outward_zero W p R).symm)
  intro n hn
  simpa only [dual_exact W hn] using hdual n hn

end CollatzConjecture.DyadicExitPotential
