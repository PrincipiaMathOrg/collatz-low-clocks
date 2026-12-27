import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.HeightOneInverseWordUnits

theorem shortcut_unit (n : ℕ) (unit : n%3≠0) : (shortcutStep n)%3≠0 := by
  unfold shortcutStep
  split
  next even =>
    obtain ⟨k, hk⟩ := even
    omega
  next odd =>
    have : n%2=1 := by
      by_contra! h
      apply odd
      exact ⟨n/2,by omega⟩
    omega

theorem iterate_unit (g : ℕ) (n : ℕ) (unit : n%3≠0) :
    ((shortcutStep^[g]) n)%3≠0 := by
  induction g generalizing n with
  | zero => exact unit
  | succ g ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (shortcut_unit n unit)

theorem original_ports (D : ℕ) (h : D%3=1) (g : ℕ) :
    ((shortcutStep^[g]) D)%3≠0 ∧ ((shortcutStep^[g]) (9*D-1))%3≠0 :=
  ⟨iterate_unit _ _ (by omega),iterate_unit _ _ (by omega)⟩

/-- An actual shifted suffix head cannot enter the inverse class which forces an E-tail. -/
theorem actual_shifted (D : ℕ) (h : D%3=1) (g : ℕ) :
    (((shortcutStep^[g]) D)+1)%3≠1 ∧ (((shortcutStep^[g]) (9*D-1))+1)%3≠1 := by
  obtain ⟨left,right⟩ := original_ports D h g
  omega

#print axioms original_ports
#print axioms actual_shifted

end CollatzConjecture.HeightOneInverseWordUnits
