import Mathlib
/-!
# Far-clock drift: first tie core (Lemma C staged slice)
Staged slice of lean-0837262b6ce5 (n-226d9c63e6 Lemma C).
Proved here: if d>=1, odd-count sequences SV, SU start at 0,
SV is monotone, SU increments by at most one, and the final
strict inequality d + SV j < SU j holds, then a first tie
d + SV t = SU t occurs at some t < j. Also V+1 = 3^d*(U+1)
for V = 3^d*(U+1)-1, and the drift-window arithmetic
i+17<=j with 5*a<=3*(j-i).
NOT established: deriving d + SV j < SU j from the meeting
T^[i]V = T^[j]U, the Y_U growth bound, shortcutOddCount
identification/monotonicity for actual orbits, Lemma B, or
either open step. Those are the open remainder.
-/
namespace CollatzConjecture.FarClockTieCore

theorem exists_first_nonpos {f : ℕ → ℤ} {j : ℕ} (hj : f j ≤ 0) :
    ∃ t ≤ j, f t ≤ 0 ∧ ∀ i < t, 0 < f i := by
  classical
  have hex : ∃ t, t ≤ j ∧ f t ≤ 0 := ⟨j, le_refl j, hj⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun i hi => ?_⟩
  have hmin := Nat.find_min hex hi
  push_neg at hmin
  have hij : i ≤ j := le_trans (Nat.le_of_lt hi) (Nat.find_spec hex).1
  have := hmin hij
  omega

/-- First tie: final strict drift inequality plus unit-step
odd counts force an exact tie strictly before j. -/
theorem first_tie {d j : ℕ} {SV SU : ℕ → ℕ}
    (hd : 1 ≤ d) (h0V : SV 0 = 0) (h0U : SU 0 = 0)
    (hmonoV : ∀ t, SV t ≤ SV (t + 1))
    (hstepU : ∀ t, SU (t + 1) ≤ SU t + 1)
    (hj : d + SV j < SU j) :
    ∃ t < j, d + SV t = SU t := by
  set f : ℕ → ℤ := fun t => (d : ℤ) + (SV t : ℤ) - (SU t : ℤ) with hf
  have hf0 : 0 < f 0 := by simp [hf, h0V, h0U]; omega
  have hfj : f j < 0 := by
    simp only [hf]
    have h : (d : ℤ) + (SV j : ℤ) < (SU j : ℤ) := by exact_mod_cast hj
    omega
  obtain ⟨t, htj, ht, hmin⟩ := exists_first_nonpos (le_of_lt hfj)
  have ht0 : t ≠ 0 := by
    rintro rfl; omega
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hprev : 0 < f s := hmin s (by omega)
  have hstep : f (s + 1) ≥ f s - 1 := by
    simp only [hf]
    have h1 : (SV s : ℤ) ≤ (SV (s + 1) : ℤ) := by exact_mod_cast hmonoV s
    have h2 : (SU (s + 1) : ℤ) ≤ (SU s : ℤ) + 1 := by exact_mod_cast hstepU s
    omega
  have hzero : f (s + 1) = 0 := by omega
  have htj' : s + 1 < j := by
    rcases Nat.lt_or_eq_of_le htj with h | h
    · exact h
    · subst h; omega
  refine ⟨s + 1, htj', ?_⟩
  simp only [hf] at hzero
  have h : (d : ℤ) + (SV (s + 1) : ℤ) = (SU (s + 1) : ℤ) := by omega
  exact_mod_cast h

/-- V = 3^d*(U+1)-1 satisfies V+1 = 3^d*(U+1). -/
theorem v_add_one {U d : ℕ} :
    (3 ^ d * (U + 1) - 1) + 1 = 3 ^ d * (U + 1) := by
  have h : 1 ≤ 3 ^ d * (U + 1) := by
    apply Nat.one_le_iff_ne_zero.mpr
    positivity
  omega

/-- Drift window: i+17<=j and 5*a<=3*(j-i) give the window
length at least 17 and 5*a+3*i<=3*j in integer form. -/
theorem drift_window {i j a : ℕ} (h17 : i + 17 ≤ j)
    (hdrift : 5 * a ≤ 3 * (j - i)) :
    17 ≤ j - i ∧ 5 * a + 3 * i ≤ 3 * j ∧ a ≤ j - i := by
  omega

/-- Growth-bound arithmetic seed: (3:ℚ)/2 = 1 + 1/2, and for
Y >= 2, 1 + 1/Y <= 3/2. -/
theorem growth_seed {Y : ℚ} (hY : 2 ≤ Y) : 1 + 1 / Y ≤ 3 / 2 := by
  have h : (1 : ℚ) / Y ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hY
  linarith

end CollatzConjecture.FarClockTieCore
