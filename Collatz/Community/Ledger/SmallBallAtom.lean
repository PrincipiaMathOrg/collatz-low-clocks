import Mathlib

namespace CollatzConjecture.SmallBallAtom

/-- The atom mass scalar from the part statement, as an exact rational. -/
noncomputable def atomMass : ℝ := 467 / 1000

theorem atomMass_pos : 0 < atomMass := by
  unfold atomMass; norm_num

theorem atomMass_lt_one : atomMass < 1 := by
  unfold atomMass; norm_num

/-- The cascade weight scalar `p₀(s) = exp (-0.18 * s)` lies in `(0, 1]`
for `s ≥ 0`. No approximate value is asserted. -/
theorem p0_mem_Ioc {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-(18 / 100) * s) ∈ Set.Ioc 0 1 := by
  constructor
  · exact Real.exp_pos _
  · rw [Real.exp_le_one_iff]
    have : (0 : ℝ) ≤ (18 / 100) * s := by positivity
    linarith

/-- A fixed atom of mass `467/1000` at arbitrarily small radius violates
every polynomial small-ball bound `C * r^m` with `m ≥ 1`: at some radius
`r = 1 / (k + 1)`, the bound is strictly below the atom mass. -/
theorem polynomial_small_ball_violated (C : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∃ k : ℕ, C * (1 / (k + 1 : ℝ)) ^ m < atomMass := by
  by_cases hC : C ≤ 0
  · refine ⟨0, ?_⟩
    have h1 : (1 / ((0 : ℕ) + 1 : ℝ)) ^ m = 1 := by norm_num
    rw [h1, mul_one]
    exact lt_of_le_of_lt hC atomMass_pos
  · have hC : 0 < C := lt_of_not_ge hC
    obtain ⟨k, hk⟩ := exists_nat_gt (C / atomMass)
    refine ⟨k, ?_⟩
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hx0 : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
    have hx1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hk1]
      have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.zero_le k
      linarith
    have hpow : (1 / ((k : ℝ) + 1)) ^ m ≤ 1 / ((k : ℝ) + 1) := by
      obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      rw [pow_succ]
      have hle : (1 / ((k : ℝ) + 1)) ^ j ≤ 1 :=
        pow_le_one₀ hx0 hx1
      calc (1 / ((k : ℝ) + 1)) ^ j * (1 / ((k : ℝ) + 1))
          ≤ 1 * (1 / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hle hx0
        _ = 1 / ((k : ℝ) + 1) := one_mul _
    calc C * (1 / ((k : ℝ) + 1)) ^ m
        ≤ C * (1 / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hpow (le_of_lt hC)
      _ < atomMass := by
          rw [mul_one_div, div_lt_iff₀ hk1]
          have hk' : C / atomMass < (k : ℝ) + 1 := by
            have hk2 : (k : ℝ) > C / atomMass := hk
            have : (0 : ℝ) ≤ (1 : ℝ) := by norm_num
            linarith
          rw [div_lt_iff₀ atomMass_pos] at hk'
          linarith [hk']

/-- Corollary form: there are no constants `C` and `m ≥ 1` for which the
atom mass is bounded by `C * r^m` at every radius `r = 1 / (k + 1)`.
Aggregate/density information alone therefore cannot yield a pointwise
polynomial small-ball estimate in the presence of such an atom. -/
theorem no_polynomial_small_ball_bound (C : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∀ k : ℕ, atomMass ≤ C * (1 / (k + 1 : ℝ)) ^ m := by
  intro h
  obtain ⟨k, hk⟩ := polynomial_small_ball_violated C hm
  exact not_lt_of_ge (h k) hk

end CollatzConjecture.SmallBallAtom
