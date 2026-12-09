import Collatz.Ledger.MinimumScoreDownstream
import Collatz.Ledger.ProtectedShortcutClocks
import Collatz.Ledger.ShortcutMarkedPhase

/-! # A gain-improving odd splice on actual marked windows -/

namespace CollatzConjecture

open Erdos1135.Tao Function

private theorem oddCount_eq_of_allOdd_for_marked_splice {k n : ℕ} (h : AllOddShortcutPrefix k n) :
    shortcutOddCount k n = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    have h₀ : ¬Even n := h 0 (by omega)
    have htail : AllOddShortcutPrefix k (shortcutStep n) := by
      intro j hj
      rw [← iterate_succ_apply]
      exact h (j+1) (by omega)
    rw [shortcutOddCount, ite_eq_right h₀, ih htail]

/-- This alternative positive unit start uses four exponent-one branches
and an exponent-three branch to replace the original exponent-one step.
The homogeneous gain increases by a factor of `81/64`. -/
theorem shortcut_marked_splice_of_mod_twoFortyThree {x : ℕ}
    (he : syracuseExponent x = 1) (hres : x % 243 = 40 ∨ x % 243 = 121) :
    ∃ u : ℕ, Odd u ∧ ¬3 ∣ u ∧ u < x ∧ 81*u+49 = 64*x ∧
      shortcutStep^[4] u = 4*x+1 ∧
      (∀ i < 4, syracuseExponent (shortcutStep^[i] u) = 1) ∧
      syracuseExponent (4*x+1) = 3 ∧
      shortcutStep^[7] u = shortcutStep x ∧ shortcutOddCount 7 u = 5 := by
  let k := x/81
  let u := 31+64*k
  have hmod : x % 81 = 40 := by omega
  have hshape : x = 40+81*k := by dsimp [k]; omega
  have hu : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  have hunit : ¬3 ∣ u := by
    rw [Nat.dvd_iff_mod_eq_zero]
    dsimp [u]
    omega
  have hdiv : (2 : ℕ)^5 ∣ u+1 := ⟨1+2*k, by dsimp [u]; omega⟩
  have hpre₅ := allOddShortcutPrefix_of_dvd_add_one hdiv
  have hpre₄ : AllOddShortcutPrefix 4 u := fun i hi => hpre₅ i (by omega)
  have hshift := shortcutIterate_add_one_of_allOdd hpre₄
  have huform : 81*(u+1) = 16*(4*x+2) := by dsimp [u]; omega
  have hhead : shortcutStep^[4] u = 4*x+1 := by
    change 16*(shortcutStep^[4] u+1) = 81*(u+1) at hshift
    omega
  have hones (i : ℕ) (hi : i < 4) : syracuseExponent (shortcutStep^[i] u) = 1 := by
    let w := shortcutStep^[i] u
    have hwo : ¬Even w := hpre₅ i (by omega)
    have hnext : Odd (shortcutStep w) := by
      apply Nat.not_even_iff_odd.mp
      have hh : shortcutStep^[i+1] u = shortcutStep w := by rw [iterate_succ_apply']
      rw [← hh]
      exact hpre₅ (i+1) (by omega)
    have hstate : (2 : ℕ)^1 * shortcutStep w = 3*w+1 := by
      rw [pow_one, shortcutStep, ite_eq_right hwo]
      have := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hwo)
      omega
    exact (two_pow_mul_odd_cancel (syracuse_odd w) hnext
      ((two_pow_syracuseExponent_mul_syracuse w).trans hstate.symm)).1
  have hxodd : Odd x := by
    have h := two_pow_syracuseExponent_mul_syracuse x
    rw [he, pow_one] at h
    exact Nat.odd_iff.mpr (by omega)
  have hxstep : shortcutStep x = syracuse x := by
    simpa only [he, iterate_one] using (shortcut_syracuse_return hxodd).1
  obtain ⟨hsib, hclock⟩ := syracuse_four_mul_add_one_eq x
  have hsibodd : Odd (4*x+1) := Nat.odd_iff.mpr (by omega)
  have hclock₃ : syracuseExponent (4*x+1) = 3 := by rw [hclock, he]
  have htail := shortcut_syracuse_return hsibodd
  rw [hclock₃, hsib, ← hxstep] at htail
  refine ⟨u, hu, hunit, by dsimp [u]; omega, by dsimp [u]; omega, hhead, hones, hclock₃, ?_, ?_⟩
  · rw [show (7 : ℕ) = 3+4 by decide, iterate_add_apply, hhead, htail.1]
  · rw [show (7 : ℕ) = 4+3 by decide, shortcutOddCount_add, hhead,
      oddCount_eq_of_allOdd_for_marked_splice hpre₄, htail.2]

set_option maxHeartbeats 700000 in
/-- A marked state in either splice class can appear on a least-score path
only after that path has already acquired the comparison gain `81/64`. -/
theorem shortcut_marked_splice_prefix_gain_ge_of_minimizing_limitScore {n x j : ℕ}
    (hn : 0 < n) (hu : HasUnboundedOrbit n)
    (hmin : ∀ v, 0 < v → ¬3 ∣ v → HasUnboundedOrbit v → shortcutLimitScore n ≤ shortcutLimitScore v)
    (hx : shortcutStep^[j] n = x) (hmarked : x % 16 = 7 ∨ x % 16 = 11 ∨ x % 16 = 15)
    (hres : x % 243 = 40 ∨ x % 243 = 121) :
    81 * 2^j ≤ 64 * 3^shortcutOddCount j n := by
  have he := (syracuse_shortOddPair_iff_mod_sixteen x).mpr hmarked |>.1
  obtain ⟨u, huo, huunit, _, _, _, _, _, hhit, hcount⟩ := shortcut_marked_splice_of_mod_twoFortyThree he hres
  have hmeet : shortcutStep^[7] u = shortcutStep^[j+1] n := by
    have hh : shortcutStep^[j+1] n = shortcutStep (shortcutStep^[j] n) := by rw [iterate_succ_apply']
    exact hhit.trans ((hh.trans (congrArg shortcutStep hx)).symm)
  have hcomparison := shortcut_downstream_gain_le_of_minimizing_limitScore hn hu hmin huo.pos huunit hmeet
  have hxo : Odd x := Nat.odd_iff.mpr (by omega)
  have hprefix : shortcutOddCount (j+1) n = shortcutOddCount j n+1 := by
    rw [shortcutOddCount_add, hx]
    simp [shortcutOddCount, Nat.not_even_iff_odd.mpr hxo]
  rw [hcount, hprefix, pow_succ (2 : ℕ) j, pow_succ (3 : ℕ) (shortcutOddCount j n)] at hcomparison
  norm_num at hcomparison
  omega

/-- In particular a marked least-score start cannot belong to either
of the two splice classes. -/
theorem shortcut_marked_splice_classes_excluded_at_minimizing_limitScore {x : ℕ}
    (hu : HasUnboundedOrbit x)
    (hmin : ∀ v, 0 < v → ¬3 ∣ v → HasUnboundedOrbit v → shortcutLimitScore x ≤ shortcutLimitScore v)
    (hmarked : x % 16 = 7 ∨ x % 16 = 11 ∨ x % 16 = 15) :
    ¬ (x % 243 = 40 ∨ x % 243 = 121) := by
  intro hres
  have hp : 0 < x := by omega
  have h := shortcut_marked_splice_prefix_gain_ge_of_minimizing_limitScore (j := 0)
    hp hu hmin (by rfl) hmarked hres
  norm_num [shortcutOddCount] at h

#print axioms shortcut_marked_splice_of_mod_twoFortyThree
#print axioms shortcut_marked_splice_prefix_gain_ge_of_minimizing_limitScore
#print axioms shortcut_marked_splice_classes_excluded_at_minimizing_limitScore

end CollatzConjecture
