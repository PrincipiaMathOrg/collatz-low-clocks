import Collatz.Ledger.PhaseCorrection
import Collatz.Ledger.BasinDensityBridge

/-!
# The first odd landing in the class two modulo three

The path before this landing contracts in two-step blocks. The result
bounds the length of the prefix used in the first-landing harmonic pairing.
-/

namespace CollatzConjecture

open Function

private theorem residue_two_of_odd_or_residue_one {x : ℕ}
    (h : ¬Even x ∨ x % 3 = 1) : shortcutStep x % 3 = 2 := by
  by_cases he : Even x
  · have hmod := h.resolve_left (not_not.mpr he)
    rw [shortcutStep, ite_eq_left he]
    have hpar := Nat.even_iff.mp he
    omega
  · rw [shortcutStep, ite_eq_right he]
    have hpar : x % 2 ≠ 0 := fun hm => he (Nat.even_iff.mpr hm)
    omega

private theorem shortcut_two_step_of_even_middle {x : ℕ} (hx : 0 < x)
    (h : ¬Even x ∨ x % 3 = 1) (he : Even (shortcutStep x)) :
    let y := shortcutStep^[2] x
    0 < y ∧ y % 3 = 1 ∧ 4 * (y - 1) ≤ 3 * (x - 1) := by
  have hmid := residue_two_of_odd_or_residue_one h
  have hpar := Nat.even_iff.mp he
  have hy : shortcutStep^[2] x = shortcutStep x / 2 := by
    rw [show (2 : ℕ) = 1 + 1 by decide, iterate_succ_apply, iterate_one]
    exact ite_eq_left he
  dsimp only
  rw [hy]
  refine ⟨by omega, by omega, ?_⟩
  by_cases hxe : Even x
  · rw [shortcutStep, ite_eq_left hxe]
    omega
  · rw [shortcutStep, ite_eq_right hxe]
    omega

/-- A bad odd start has a first subsequent odd state equal to two modulo three.
The index has the form `2*m+1`, where `(4/3)^m ≤ x-1`. -/
theorem exists_shortcut_first_odd_residue_two {x : ℕ} (hx : 0 < x)
    (hentry : ¬Even x ∨ x % 3 = 1) (hbad : ¬ShortcutReachesOne x) :
    ∃ m : ℕ,
      (∀ j, 0 < j → j < 2 * m + 1 →
        ¬(¬Even (shortcutStep^[j] x) ∧ shortcutStep^[j] x % 3 = 2)) ∧
      ¬Even (shortcutStep^[2 * m + 1] x) ∧
      shortcutStep^[2 * m + 1] x % 3 = 2 ∧
      4 ^ m ≤ 3 ^ m * (x - 1) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    have hx1 : 1 < x := by
      have hne : x ≠ 1 := fun he => hbad (by simpa only [he] using shortcutReachesOne_one)
      omega
    by_cases he : Even (shortcutStep x)
    · let y := shortcutStep^[2] x
      obtain ⟨hy, hyres, hybound⟩ := shortcut_two_step_of_even_middle hx hentry he
      change 0 < y at hy
      change y % 3 = 1 at hyres
      change 4 * (y - 1) ≤ 3 * (x - 1) at hybound
      have hylt : y < x := by omega
      have hshift (j : ℕ) : shortcutStep^[j + 2] x = shortcutStep^[j] y := by
        rw [iterate_add_apply]
      have hbadY : ¬ShortcutReachesOne y := by
        rintro ⟨j, hj⟩
        exact hbad ⟨j + 2, (hshift j).trans hj⟩
      obtain ⟨m, hfirst, hmOdd, hmRes, hmBound⟩ := ih y hylt hy (.inr hyres) hbadY
      have hlast : shortcutStep^[2 * (m + 1) + 1] x = shortcutStep^[2 * m + 1] y := by
        rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, hshift]
      refine ⟨m + 1, ?_, by rwa [hlast], by rwa [hlast], ?_⟩
      · intro j hj hjlt
        rcases lt_trichotomy j 2 with hlow | rfl | hhigh
        · have hj1 : j = 1 := by omega
          subst j
          simpa only [iterate_one] using (fun h : ¬Even (shortcutStep x) ∧
            shortcutStep x % 3 = 2 => h.1 he)
        · intro h
          have hres : y % 3 = 2 := h.2
          omega
        · have hstate : shortcutStep^[j] x = shortcutStep^[j - 2] y := by
            simpa only [Nat.sub_add_cancel hhigh.le] using hshift (j - 2)
          rw [hstate]
          exact hfirst _ (by omega) (by omega)
      · calc
          4 ^ (m + 1) = 4 * 4 ^ m := by rw [pow_succ, mul_comm]
          _ ≤ 4 * (3 ^ m * (y - 1)) := Nat.mul_le_mul_left _ hmBound
          _ = 3 ^ m * (4 * (y - 1)) := by ring
          _ ≤ 3 ^ m * (3 * (x - 1)) := Nat.mul_le_mul_left _ hybound
          _ = 3 ^ (m + 1) * (x - 1) := by rw [pow_succ]; ring
    · refine ⟨0, ?_, ?_, ?_, ?_⟩
      · intro j hj hjlt
        omega
      · simpa only [Nat.mul_zero, Nat.zero_add, iterate_one] using he
      · simpa only [Nat.mul_zero, Nat.zero_add, iterate_one] using
          residue_two_of_odd_or_residue_one hentry
      · simp only [pow_zero, one_mul]
        omega

private theorem exists_pow_mul_mod_27 :
    ∀ r : Fin 27, r.val % 3 ≠ 0 →
      ∃ e : Fin 19, 0 < e.val ∧ (2 ^ e.val * r.val) % 27 = 25 := by
  decide

/-- Every positive target prime to three has an odd predecessor equal to eight modulo nine. -/
theorem exists_odd_residue_eight_predecessor {x : ℕ} (hunit : ¬3 ∣ x) :
    ∃ y, 0 < y ∧ ¬Even y ∧ y % 9 = 8 ∧ reachesTarget x y := by
  let r : Fin 27 := ⟨x % 27, Nat.mod_lt _ (by decide)⟩
  have hr : r.val % 3 ≠ 0 := by
    have hx : x % 3 ≠ 0 := fun h => hunit (Nat.dvd_of_mod_eq_zero h)
    change (x % 27) % 3 ≠ 0
    omega
  obtain ⟨e, he, ht⟩ := exists_pow_mul_mod_27 r hr
  have ht' : (2 ^ e.val * x) % 27 = 25 := by
    rw [Nat.mul_mod] at ht ⊢
    simpa only [r, Nat.mod_mod] using ht
  let y := (2 ^ e.val * x - 1) / 3
  have hyEq : 3 * y + 1 = 2 ^ e.val * x := by
    dsimp [y]
    omega
  have heven : Even (2 ^ e.val * x) := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    rw [hj, pow_succ]
    exact ⟨2 ^ j * x, by ring⟩
  have hyOdd : ¬Even y := by
    rw [Nat.even_iff] at heven ⊢
    omega
  have hyRes : y % 9 = 8 := by omega
  exact ⟨y, by omega, hyOdd, hyRes, e.val + 1, iterate_collatzStep_of_odd_affine hyOdd hyEq⟩

/-- Convergence on odd starts equal to eight modulo nine suffices for the full conjecture. -/
theorem collatz_of_odd_residue_eight
    (h : ∀ y : ℕ, 0 < y → ¬Even y → y % 9 = 8 → ReachesOne y)
    (n : ℕ) (hn : 0 < n) : ∃ i, collatzStep^[i] n = 1 := by
  by_contra hbad
  obtain ⟨x, _, hunit, _, hxBad⟩ := exists_bad_unit_of_not_reachesOne hn hbad
  obtain ⟨y, hy, hyOdd, hyRes, i, hi⟩ := exists_odd_residue_eight_predecessor hunit
  apply hxBad
  rw [← hi]
  exact (reachesOne_iff_iterate i y).2 (h y hy hyOdd hyRes)

#print axioms exists_shortcut_first_odd_residue_two
#print axioms exists_odd_residue_eight_predecessor
#print axioms collatz_of_odd_residue_eight

end CollatzConjecture
