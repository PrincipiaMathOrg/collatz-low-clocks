import Collatz.Ledger.CycleNativeEpisodeStreak

namespace CollatzConjecture

open Function

/-- The next run contributes its shared dyadic factor to the divisibility
required at the entrance to a repeated native episode. -/
theorem nativeShortcutEpisode_streak_terminal_two_pow_dvd {m l e r x : ℕ}
    (he : ∀ j < e, NativeShortcutEpisode m l (shortcutStep^[(m + l) * j] x))
    (hend : (2 : ℕ) ^ r ∣ shortcutStep^[(m + l) * e] x + 1) :
    (2 : ℤ) ^ ((m + l) * e + min m r) ∣
      ((2 : ℤ) ^ (m + l) - (3 : ℤ) ^ m) * ((x : ℤ) + 1) -
        ((2 : ℤ) ^ (m + l) - (2 : ℤ) ^ m) := by
  let h := m + l
  let d := min m r
  let c : ℤ := (3 : ℤ) ^ m - (2 : ℤ) ^ m
  let y := shortcutStep^[h * e] x
  have hw : ∀ j < e, (2 : ℤ) ^ h * (shortcutStep^[h * (j + 1)] x : ℤ) =
      (3 : ℤ) ^ m * (shortcutStep^[h * j] x : ℤ) + c := by
    intro j hj
    have ha := (he j hj).affine
    have hi : shortcutStep^[m + l] (shortcutStep^[(m + l) * j] x) =
        shortcutStep^[(m + l) * (j + 1)] x := by
      rw [← iterate_add_apply, Nat.mul_succ, Nat.add_comm]
    rw [hi] at ha
    exact ha
  have hshift (v : ℕ) : ((2 : ℤ) ^ h - (3 : ℤ) ^ m) * ((v : ℤ) + 1) -
      ((2 : ℤ) ^ h - (2 : ℤ) ^ m) = ((2 : ℤ) ^ h - (3 : ℤ) ^ m) * (v : ℤ) - c := by
    dsimp [c]
    ring
  have hpower (n : ℕ) (hn : d ≤ n) : (2 : ℤ) ^ d ∣ (2 : ℤ) ^ n := by
    refine ⟨(2 : ℤ) ^ (n - d), ?_⟩
    rw [← pow_add, show d + (n - d) = n by omega]
  have hyr : (2 : ℤ) ^ r ∣ (y : ℤ) + 1 := by
    obtain ⟨a, ha⟩ := (show (2 : ℕ) ^ r ∣ y + 1 from hend)
    exact ⟨a, by exact_mod_cast ha⟩
  have hym : (2 : ℤ) ^ d ∣ (y : ℤ) + 1 :=
    (hpower r (min_le_right m r)).trans hyr
  have hh : d ≤ h := (min_le_left m r).trans (Nat.le_add_right m l)
  have hy : (2 : ℤ) ^ d ∣ ((2 : ℤ) ^ h - (3 : ℤ) ^ m) * (y : ℤ) - c := by
    rw [← hshift]
    exact dvd_sub (dvd_mul_of_dvd_right hym _)
      (dvd_sub (hpower h hh) (hpower m (min_le_left m r)))
  have hc : IsCoprime (2 : ℤ) 3 := ⟨-1, 1, by norm_num⟩
  have hcop : IsCoprime ((2 : ℤ) ^ (h * e + d)) ((3 : ℤ) ^ (m * e)) :=
    hc.pow_left.pow_right
  change (2 : ℤ) ^ (h * e + d) ∣
    ((2 : ℤ) ^ h - (3 : ℤ) ^ m) * ((x : ℤ) + 1) - ((2 : ℤ) ^ h - (2 : ℤ) ^ m)
  rw [hshift]
  apply hcop.dvd_of_dvd_mul_left
  rw [← repeatedShortcutAffine_centered hw, pow_add]
  exact mul_dvd_mul dvd_rfl hy

#print axioms nativeShortcutEpisode_streak_terminal_two_pow_dvd

end CollatzConjecture
