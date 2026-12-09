import Collatz.Ledger.NegativeCycleMerger
import Collatz.Ledger.ShortcutFirstOddRelocation
import Collatz.Ledger.SignedFiveAdaptive

/-! A shift can relocate the first odd input even when clearing denominators
on the original branch has lost its negative signed reference. -/

namespace CollatzConjecture

open Function

/-- The first odd input moves two places earlier under this shift. Both
trajectories have one odd input and the same endpoint at the common clock. -/
theorem shortcut_signedExit_oddRelocation (f k : ℕ) :
    let b := 2 ^ (f + 2) * (2 * k + 1)
    shortcutStep^[f + 3] b = 3 * k + 2 ∧
      shortcutOddCount (f + 3) b = 1 ∧
      shortcutStep^[f + 3] (b + 2 ^ f) = 3 * k + 2 ∧
      shortcutOddCount (f + 3) (b + 2 ^ f) = 1 := by
  have hleft := (shortcut_oneOddPrefix_of_dyadic_affine (i := f + 2) (e := 1)
    (x := 2 * k + 1) (y := 3 * k + 2)
    (Nat.odd_iff.mpr (by omega)) (by decide) (by norm_num; omega)).2
  have hright := (shortcut_oneOddPrefix_of_dyadic_affine (i := f) (e := 3)
    (x := 8 * k + 5) (y := 3 * k + 2)
    (Nat.odd_iff.mpr (by omega)) (by decide) (by norm_num; omega)).2
  have hshape : 2 ^ f * (8 * k + 5) = 2 ^ (f + 2) * (2 * k + 1) + 2 ^ f := by
    rw [pow_add]
    norm_num
    ring
  exact ⟨hleft.1, hleft.2, by simpa only [hshape] using hright.1,
    by simpa only [hshape] using hright.2⟩

/-- A merger with the exit whose signed phase is minus one yields a smaller
positive unit whenever the pure-odd comparison source fits below the start. -/
theorem signedExit_smallerVisitor_of_shiftMerge {a d clock r m i j : ℕ} (hm : 0 < m)
    (hsize : 2 ^ r * (3 * m) - 1 < a)
    (hvisit : shortcutStep^[clock] a = 3 ^ (r + 1) * m - d)
    (hmerge : shortcutStep^[i] (3 ^ (r + 1) * m - d) =
      shortcutStep^[j] (3 ^ (r + 1) * m - 1)) :
    ∃ x, 0 < x ∧ ¬ 3 ∣ x ∧ x < a ∧
      shortcutStep^[i + clock] a = shortcutStep^[j + r] x := by
  let x := 2 ^ r * (3 * m) - 1
  have hx : x + 1 = 2 ^ r * (3 * m) := Nat.sub_add_cancel (by
    have hp : 0 < 2 ^ r * (3 * m) := by positivity
    omega)
  have hform : x + 1 = 3 * (2 ^ r * m) := hx.trans (by ring)
  have hp : 0 < 2 ^ r * m := by positivity
  have hodd : AllOddShortcutPrefix r x :=
    allOddShortcutPrefix_of_dvd_add_one (by rw [hx]; exact dvd_mul_right _ _)
  have hscale := shortcutIterate_add_one_of_allOdd hodd
  have hprod : 3 ^ r * (2 ^ r * (3 * m)) = 2 ^ r * (3 ^ (r + 1) * m) := by
    rw [pow_succ]
    ring
  rw [hx, hprod] at hscale
  have hstep := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ r) hscale
  have hxHit : shortcutStep^[r] x = 3 ^ (r + 1) * m - 1 := by omega
  refine ⟨x, by omega, ?_, hsize, ?_⟩
  · rintro ⟨q, hq⟩
    omega
  · rwa [iterate_add_apply, iterate_add_apply, hvisit, hxHit]

/-- The whole exit class that makes the cleared minus-five reference
nonpositive is excluded as a least unbounded unit. -/
theorem signedFive_protectedExit_excluded_of_leastUnboundedUnit {n m : ℕ} (hm : 0 < m)
    (hun : HasUnboundedOrbit (2 ^ (3 * (n + 1)) * m - 5))
    (hmin : ∀ x, 0 < x → x < 2 ^ (3 * (n + 1)) * m - 5 →
      ¬ 3 ∣ x → HasBoundedOrbit x) : 3 ^ (2 * (n + 1)) * m % 32 ≠ 21 := by
  intro hgate
  let v := 3 ^ (2 * (n + 1)) * m
  let k := v / 32
  change v % 32 = 21 at hgate
  have hv : v = 21 + 32 * k := by dsimp only [k]; omega
  have hb : v - 5 = 2 ^ (2 + 2) * (2 * k + 1) := by norm_num; omega
  have hc : v - 1 = 2 ^ (2 + 2) * (2 * k + 1) + 2 ^ 2 := by norm_num; omega
  obtain ⟨hl, _, hr, _⟩ := shortcut_signedExit_oddRelocation 2 k
  have hmerge : shortcutStep^[5] (v - 5) = shortcutStep^[5] (v - 1) := by
    rw [hb, hc]
    exact hl.trans hr.symm
  have hlarge : 5 ≤ 2 ^ (2 * n + 1) * m := by
    by_cases hz : n = 0
    · subst n
      norm_num [v] at hv ⊢
      omega
    · have hpow : 8 ≤ (2 : ℕ) ^ (2 * n + 1) := by
        change (2 : ℕ) ^ 3 ≤ _
        exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
      exact (by decide : 5 ≤ 8).trans (hpow.trans (by
        simpa using Nat.mul_le_mul_left (2 ^ (2 * n + 1)) hm))
  have hcompare : 4 * (2 ^ (2 * n + 1) * m) ≤ 2 ^ (3 * (n + 1)) * m := calc
    _ = 2 ^ ((2 * n + 1) + 2) * m := by rw [pow_add]; norm_num; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide : 0 < (2 : ℕ)) (by omega))
  have hlocal : 3 * (2 ^ (2 * n + 1) * m) - 1 < 4 * (2 ^ (2 * n + 1) * m) - 5 := by
    omega
  have hsize : 2 ^ (2 * n + 1) * (3 * m) - 1 < 2 ^ (3 * (n + 1)) * m - 5 := by
    rw [show 2 ^ (2 * n + 1) * (3 * m) = 3 * (2 ^ (2 * n + 1) * m) by ring]
    exact hlocal.trans_le (Nat.sub_le_sub_right hcompare 5)
  have he : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
  have haHit := shortcut_signedFive_periods_of_positive (n := n + 1) (by omega) hm
  obtain ⟨x, hx, hunit, hlt, hcontact⟩ := signedExit_smallerVisitor_of_shiftMerge
    (r := 2 * n + 1) hm hsize (by simpa only [he] using haHit)
    (by simpa only [he] using hmerge)
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hun
    ((hasBoundedOrbit_iff_of_commonShortcutEndpoint hcontact).2 (hmin x hx hlt hunit))

/-- The corresponding whole exit class after minus seventeen is excluded
by the same relocation, with two additional initial halvings. -/
theorem signedSeventeen_protectedExit_excluded_of_leastUnboundedUnit {n m : ℕ}
    (hm : 0 < m) (hun : HasUnboundedOrbit (2 ^ (11 * (n + 1)) * m - 17))
    (hmin : ∀ x, 0 < x → x < 2 ^ (11 * (n + 1)) * m - 17 →
      ¬ 3 ∣ x → HasBoundedOrbit x) : 3 ^ (7 * (n + 1)) * m % 128 ≠ 81 := by
  intro hgate
  let v := 3 ^ (7 * (n + 1)) * m
  let k := v / 128
  change v % 128 = 81 at hgate
  have hv : v = 81 + 128 * k := by dsimp only [k]; omega
  have hb : v - 17 = 2 ^ (4 + 2) * (2 * k + 1) := by norm_num; omega
  have hc : v - 1 = 2 ^ (4 + 2) * (2 * k + 1) + 2 ^ 4 := by norm_num; omega
  obtain ⟨hl, _, hr, _⟩ := shortcut_signedExit_oddRelocation 4 k
  have hmerge : shortcutStep^[7] (v - 17) = shortcutStep^[7] (v - 1) := by
    rw [hb, hc]
    exact hl.trans hr.symm
  have hpow : 4 ≤ (2 : ℕ) ^ (7 * n + 6) := by
    change (2 : ℕ) ^ 2 ≤ _
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  have hlarge : 4 ≤ 2 ^ (7 * n + 6) * m := hpow.trans (by
    simpa using Nat.mul_le_mul_left (2 ^ (7 * n + 6)) hm)
  have hcompare : 8 * (2 ^ (7 * n + 6) * m) ≤ 2 ^ (11 * (n + 1)) * m := calc
    _ = 2 ^ ((7 * n + 6) + 3) * m := by rw [pow_add]; norm_num; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide : 0 < (2 : ℕ)) (by omega))
  have hlocal : 3 * (2 ^ (7 * n + 6) * m) - 1 < 8 * (2 ^ (7 * n + 6) * m) - 17 := by
    omega
  have hsize : 2 ^ (7 * n + 6) * (3 * m) - 1 < 2 ^ (11 * (n + 1)) * m - 17 := by
    rw [show 2 ^ (7 * n + 6) * (3 * m) = 3 * (2 ^ (7 * n + 6) * m) by ring]
    exact hlocal.trans_le (Nat.sub_le_sub_right hcompare 17)
  have he : 7 * n + 6 + 1 = 7 * (n + 1) := by omega
  have haHit : shortcutStep^[11 * (n + 1)] (2 ^ (11 * (n + 1)) * m - 17) = v - 17 := by
    dsimp only [v]
    rw [pow_mul, pow_mul, show (2 : ℕ) ^ 11 = 2048 by decide, show (3 : ℕ) ^ 7 = 2187 by decide]
    exact shortcutIterate_minusSeventeenBlocks (n + 1) m hm
  obtain ⟨x, hx, hunit, hlt, hcontact⟩ := signedExit_smallerVisitor_of_shiftMerge
    (r := 7 * n + 6) hm hsize (by simpa only [he] using haHit)
    (by simpa only [he] using hmerge)
  exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).1 hun
    ((hasBoundedOrbit_iff_of_commonShortcutEndpoint hcontact).2 (hmin x hx hlt hunit))

#print axioms shortcut_signedExit_oddRelocation
#print axioms signedExit_smallerVisitor_of_shiftMerge
#print axioms signedFive_protectedExit_excluded_of_leastUnboundedUnit
#print axioms signedSeventeen_protectedExit_excluded_of_leastUnboundedUnit

end CollatzConjecture
