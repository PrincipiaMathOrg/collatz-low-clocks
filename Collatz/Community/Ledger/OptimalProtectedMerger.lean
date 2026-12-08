import Collatz.Community.Ledger.ProtectedMerger
namespace CollatzConjecture.ProtectedMerger
open Function

private theorem no_growth_into_multiple_three (i z : ℕ)
    (hd : 3 ∣ shortcutStep^[i] z) : shortcutStep^[i] z ≤ z := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply'] at hd ⊢
    obtain ⟨he,hp⟩ := (shortcutStep_dvd_three_iff _).mp hd
    rw [shortcutStep,ite_eq_left he]
    exact (Nat.div_le_self _ _).trans (ih hp)

/-- No pair of clocks through F+1 suffices anywhere in this protected band. -/
theorem extra_clock_obstruction {F n : ℕ} (hF : 2 ≤ F) (hn : 0<n)
    (hd : 2^F ∣ n+1) (ht : 3^F ∣ n) (he : Even (shortcutStep^[F] n)) :
    ∀ f ≤ F+1, ∀ i ≤ F+1, ∀ z<n, shortcutStep^[i] z ≠ shortcutStep^[f] n := by
  intro f hf i hi z hz hm
  have hoc := shortcutOddCount_le i z
  by_cases hf0 : f=0
  · subst f
    change shortcutStep^[i] z=n at hm
    have h3 : 3 ∣ n := (dvd_pow_self 3 (by omega : F≠0)).trans ht
    have hle := no_growth_into_multiple_three i z (hm ▸ h3)
    omega
  by_cases hf' : f≤F
  · have h := shortcutClockProtected_of_dvd hn hd ht f hf' i z hz hm
    omega
  · have hf1 : f=F+1 := by omega
    rw [hf1] at hm
    have hl := oddCount_gt_of_smaller_shortcutMerger_allOdd_then_even hF hn hz
      (allOddShortcutPrefix_of_dvd_add_one hd) he hm
    have hv := (Nat.pow_dvd_iff_le_multiplicity (by decide : (3:ℕ)≠1) (Nat.ne_of_gt hn)).mp ht
    omega

theorem optimal_half_visitor {k n t z : ℕ} (hk : 1≤k) (hn : 0<n)
    (hnt : n+1=2^(k+1)*t) (hzt : z+1=2^k*t) (hmod : 3^k*t%4=3)
    (ht : 3^(k+1) ∣ n) :
    shortcutStep^[k+3] n = shortcutStep^[k+2] z ∧
    ∀ f ≤ k+2, ∀ i ≤ k+2, ∀ v<n, shortcutStep^[i] v ≠ shortcutStep^[f] n := by
  refine ⟨half_visitor hnt hzt hmod,?_⟩
  apply extra_clock_obstruction (F:=k+1) (by omega) hn ⟨t,hnt⟩ ht
  have e := shortcutIterate_add_one_of_allOdd (allOddShortcutPrefix_of_dvd_add_one (show 2^(k+1) ∣ n+1 from ⟨t,hnt⟩))
  rw [hnt,show 3^(k+1)*(2^(k+1)*t)=2^(k+1)*(3^(k+1)*t) by ring] at e
  have he := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^(k+1)) e
  rw [show 3^(k+1)*t=3*(3^k*t) by ring] at he
  exact Nat.even_iff.mpr (by omega)
end CollatzConjecture.ProtectedMerger
