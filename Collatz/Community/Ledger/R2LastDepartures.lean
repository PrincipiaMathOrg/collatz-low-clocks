import Collatz.Community.Ledger.R2ModularClock

namespace CollatzConjecture.LeastShifted.R2

theorem shifted_step_of_odd {x : ℕ} (hx : ¬Even x) :
    2 * (shortcutStep x + 1) = 3 * (x + 1) := by
  have hm : x % 2 ≠ 0 := fun h => hx (Nat.even_iff.mpr h)
  simp only [shortcutStep, ite_eq_right hx]
  omega

theorem first_height_guard {R z : ℕ} (hz : 0 < z) (hz4 : 4 ∣ z)
    (hR : Even R) (hthree : ¬3 ∣ R) (hheight : 2 * R < 3 * z + 3) :
    R < shortcutStep (z - 1) := by
  obtain ⟨q, hq⟩ := hz4
  have hxodd : ¬Even (z - 1) := by
    rw [Nat.even_iff]
    omega
  have hs : shortcutStep (z - 1) + 1 = 6 * q := by
    simp only [shortcutStep, ite_eq_right hxodd]
    omega
  have hmod := Nat.even_iff.mp hR
  by_contra hn
  have hR' : R = shortcutStep (z - 1) + 1 := by omega
  apply hthree
  exact ⟨2 * q, by omega⟩

theorem after_even_equation {d p z : ℕ} (hs : Shape d p)
    (hz : 0 < z) (hm : ModularTest d p z) :
    2 ^ (p + 1) * shortcutStep^[p + 1] (z - 1) + 2 ^ p = 3 ^ p * z := by
  have hr := (modularTest_iff_residue hs).mp hm
  rcases hs with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;> rcases hp with rfl | rfl
  · have hb := (modularTest_iff_parityBlock (by simp [Shape] : Shape 4 2) hz).mp hm
    have ho : ¬Even (shortcutStep^[3] (z - 1)) := by
      simpa using hb.1 3 (by decide)
    have hstep : 2 * (shortcutStep^[4] (z - 1) + 1) =
        3 * (shortcutStep^[3] (z - 1) + 1) := by
      simpa only [Function.iterate_succ_apply'] using shifted_step_of_odd ho
    have he := shifted_endpoint_equation (by simp [Shape] : Shape 4 2) hm
    change 16 * (shortcutStep^[4] (z - 1) + 1) = 27 * z + 12 at he
    change 8 * shortcutStep^[3] (z - 1) + 4 = 9 * z
    omega
  · have he := shifted_endpoint_equation (by simp [Shape] : Shape 4 3) hm
    change 16 * (shortcutStep^[4] (z - 1) + 1) = 27 * z + 8 at he
    change 16 * shortcutStep^[4] (z - 1) + 8 = 27 * z
    omega
  · norm_num [seedResidue] at hr
    have hmod : z % 64 = 40 := by omega
    have ht : ModularTest 4 3 z :=
      (modularTest_iff_residue (by simp [Shape] : Shape 4 3)).mpr (by simpa [seedResidue] using hmod)
    have he := shifted_endpoint_equation (by simp [Shape] : Shape 4 3) ht
    change 16 * (shortcutStep^[4] (z - 1) + 1) = 27 * z + 8 at he
    change 16 * shortcutStep^[4] (z - 1) + 8 = 27 * z
    omega
  · have he := shifted_endpoint_equation (by simp [Shape] : Shape 5 4) hm
    change 32 * (shortcutStep^[5] (z - 1) + 1) = 81 * z + 16 at he
    change 32 * shortcutStep^[5] (z - 1) + 16 = 81 * z
    omega

theorem late_even_height_guard {R d p z : ℕ} (hs : Shape d p) (hz : 0 < z)
    (hm : ModularTest d p z) (hp : 3 ≤ p) (hR : 32 ≤ R)
    (hheight : 2 * R < 3 * z + 3) :
    R < shortcutStep^[p + 1] (z - 1) := by
  have he := after_even_equation hs hz hm
  rcases hs with ⟨rfl, hpos⟩ | ⟨rfl, hpos⟩ <;> rcases hpos with rfl | rfl <;>
    norm_num at he ⊢ <;> omega

theorem early_even_height_guard {R z Z : ℕ} (hz : 0 < z)
    (hm : ModularTest 4 2 z) (hR64 : 64 ∣ R)
    (hheight : 8 * R < 9 * z + 9)
    (hnext : shortcutStep^[4] (z - 1) + 1 = Z) (hnot32 : ¬32 ∣ Z) :
    R < shortcutStep^[3] (z - 1) := by
  have hb := (modularTest_iff_parityBlock (by simp [Shape] : Shape 4 2) hz).mp hm
  have ho : ¬Even (shortcutStep^[3] (z - 1)) := by
    simpa using hb.1 3 (by decide)
  have hodd : shortcutStep^[3] (z - 1) % 2 ≠ 0 :=
    fun h => ho (Nat.even_iff.mpr h)
  have he := after_even_equation (by simp [Shape] : Shape 4 2) hz hm
  change 8 * shortcutStep^[3] (z - 1) + 4 = 9 * z at he
  have hstep : 2 * (shortcutStep^[4] (z - 1) + 1) =
      3 * (shortcutStep^[3] (z - 1) + 1) := by
    simpa only [Function.iterate_succ_apply'] using shifted_step_of_odd ho
  obtain ⟨q, hq⟩ := hR64
  by_contra hn
  have hR' : R = shortcutStep^[3] (z - 1) + 1 := by omega
  apply hnot32
  refine ⟨3 * q, ?_⟩
  omega

theorem block_above_cutoff {d p x R : ℕ} (hb : ParityBlock d p x)
    (hfirst : R < shortcutStep x) (heven : R < shortcutStep^[p + 1] x) :
    ∀ j, 0 < j → j ≤ d → R < shortcutStep^[j] x := by
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj hle
    by_cases hz : j = 0
    · subst j
      simpa using hfirst
    by_cases hp : j = p
    · subst j
      exact heven
    have hprev : R < shortcutStep^[j] x := ih (by omega) (by omega)
    have ho : ¬Even (shortcutStep^[j] x) := by
      intro h
      exact hp ((hb.1 j (by omega)).mp h)
    rw [Function.iterate_succ_apply']
    simp only [shortcutStep, ite_eq_right ho]
    omega

namespace ModularClock

theorem block_height_guards {θ : ℝ} (C : ModularClock θ) (R : ℕ → ℕ)
    (hlarge : ∀ m, 32 ≤ R m) (h64 : ∀ m, 64 ∣ R m)
    (hthree : ∀ m, ¬3 ∣ R m)
    (hheight : ∀ m, 2 * R m < 3 * C.seed m + 3)
    (hearly : ∀ m, C.position m = 2 → 8 * R m < 9 * C.seed m + 9) (m : ℕ) :
    R m < shortcutStep (C.seed m - 1) ∧
      R m < shortcutStep^[C.position m + 1] (C.seed m - 1) := by
  have heven : Even (R m) := by
    rw [Nat.even_iff]
    obtain ⟨q, hq⟩ := h64 m
    omega
  refine ⟨first_height_guard (C.positive m) (C.seed_four m) heven (hthree m) (hheight m), ?_⟩
  by_cases hp : C.position m = 2
  · have hd : C.length m = 4 := by
      rcases C.shape m with ⟨hd, hpos⟩ | ⟨hd, hpos⟩
      · exact hd
      · rcases hpos with hpos | hpos <;> omega
    have ht : ModularTest 4 2 (C.seed m) := by simpa [hd, hp] using C.test m
    have hn : shortcutStep^[4] (C.seed m - 1) + 1 = C.seed (m + 1) := by
      simpa [hd] using C.adjacent_seed m
    have hnot := modular_seed_not_dvd_32 (C.shape (m + 1)) (C.test (m + 1))
    simpa [hp] using early_even_height_guard (C.positive m) ht (h64 m) (hearly m hp) hn hnot
  · have hp3 : 3 ≤ C.position m := by
      rcases C.shape m with ⟨hd, hpos⟩ | ⟨hd, hpos⟩ <;>
        rcases hpos with hpos | hpos <;> omega
    exact late_even_height_guard (C.shape m) (C.positive m) (C.test m)
      hp3 (hlarge m) (hheight m)

theorem last_departures {θ : ℝ} (C : ModularClock θ) (R : ℕ → ℕ)
    (hle : ∀ m, C.seed m ≤ R m)
    (hlarge : ∀ m, 32 ≤ R m) (h64 : ∀ m, 64 ∣ R m)
    (hthree : ∀ m, ¬3 ∣ R m) (hmono : ∀ m, R m ≤ R (m + 1))
    (hheight : ∀ m, 2 * R m < 3 * C.seed m + 3)
    (hearly : ∀ m, C.position m = 2 → 8 * R m < 9 * C.seed m + 9) :
    ∀ m, C.seed m - 1 ≤ R m ∧ ∀ k, 0 < k →
      R m < shortcutStep^[k] (C.seed m - 1) := by
  have hblock (m : ℕ) : ∀ j, 0 < j → j ≤ C.length m →
      R m < shortcutStep^[j] (C.seed m - 1) := by
    obtain ⟨hf, he⟩ := C.block_height_guards R hlarge h64 hthree hheight hearly m
    exact block_above_cutoff (C.parity m) hf he
  have hfuture : ∀ k m, 0 < k → R m < shortcutStep^[k] (C.seed m - 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro m hk
      by_cases hsmall : k ≤ C.length m
      · exact hblock m k hk hsmall
      · have hd : 0 < C.length m := by
          rcases C.shape m with ⟨hd, hp⟩ | ⟨hd, hp⟩ <;> omega
        have hu : 0 < k - C.length m := by omega
        have hlt : k - C.length m < k := by omega
        have hn := ih (k - C.length m) hlt (m + 1) hu
        have hclock : k = (k - C.length m) + C.length m := by omega
        rw [hclock, Function.iterate_add_apply, C.step m]
        exact lt_of_le_of_lt (hmono m) hn
  intro m
  exact ⟨by have := hle m; omega, fun k hk => hfuture k m hk⟩

end ModularClock

#print axioms first_height_guard
#print axioms after_even_equation
#print axioms late_even_height_guard
#print axioms early_even_height_guard
#print axioms block_above_cutoff
#print axioms ModularClock.block_height_guards
#print axioms ModularClock.last_departures

end CollatzConjecture.LeastShifted.R2
