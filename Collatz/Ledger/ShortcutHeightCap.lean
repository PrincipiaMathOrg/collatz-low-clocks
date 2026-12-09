import Collatz.Ledger.CriticalShortcutPrefixes

/-! # Parity coding imposed by a height cap -/

namespace CollatzConjecture

open Function

/-- The least odd count compatible with a noncontracting word of length `h`. -/
noncomputable def criticalOddCount (h : ℕ) : ℕ :=
  ⌈(h : ℝ) * Real.log 2 / Real.log 3⌉₊

/-- A critical prefix ending at height at most `3^r * x` allows fewer than
`r` additional odd inputs above the least noncontracting count. -/
theorem shortcutOddCount_interval_of_height_cap {h x r : ℕ} (hx : 0 < x) (hr : 0 < r)
    (hcritical : 2 ^ h ≤ shortcutSlope h x) (hcap : shortcutStep^[h] x ≤ 3 ^ r * x) :
    criticalOddCount h ≤ shortcutOddCount h x ∧
      shortcutOddCount h x < criticalOddCount h + r := by
  by_cases hh : h = 0
  · subst h
    simpa [criticalOddCount, shortcutOddCount] using hr
  let K := shortcutOddCount h x
  have hmul : (3 : ℕ)^K * x ≤ (3 ^ r * 2 ^ h) * x := by
    calc
      _ = shortcutSlope h x * x := by rw [shortcutSlope_eq_three_pow]
      _ ≤ 2 ^ h * shortcutStep^[h] x := shortcutSlope_mul_le_shortcutIterate h x
      _ ≤ 2 ^ h * (3 ^ r * x) := Nat.mul_le_mul_left _ hcap
      _ = _ := by ring
  have hU : (3 : ℕ)^K ≤ 3 ^ r * 2 ^ h := Nat.le_of_mul_le_mul_right hmul hx
  have hOdd : Odd ((3 : ℕ)^K) := (by decide : Odd (3 : ℕ)).pow
  have hEven : Even ((3 : ℕ)^r * 2 ^ h) := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hh
    rw [hj, Nat.even_iff, pow_succ]
    simp [Nat.mul_mod]
  have hU' : (3 : ℕ)^K < 3 ^ r * 2 ^ h := by
    refine lt_of_le_of_ne hU ?_
    intro he
    exact ((Nat.not_even_iff_odd).2 hOdd) (he.symm ▸ hEven)
  have hL : (2 : ℕ)^h ≤ 3 ^ K := by
    simpa only [K, shortcutSlope_eq_three_pow] using hcritical
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogL := Real.log_le_log (by positivity : 0 < (2 : ℝ)^h)
    (show (2 : ℝ)^h ≤ (3 : ℝ)^K by exact_mod_cast hL)
  have hlogU := (Real.log_lt_log_iff (by positivity : 0 < (3 : ℝ)^K)
    (by positivity : 0 < (3 : ℝ)^r * 2 ^ h)).2
      (show (3 : ℝ)^K < (3 : ℝ)^r * 2 ^ h by exact_mod_cast hU')
  rw [Real.log_pow, Real.log_pow] at hlogL
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow] at hlogU
  let z := (h : ℝ) * Real.log 2 / Real.log 3
  have hz : z ≤ (criticalOddCount h : ℝ) := Nat.ceil_le.mp le_rfl
  have hzK : z ≤ (K : ℝ) := (div_le_iff₀ hlog3).2 hlogL
  have hKz : (K : ℝ) - (r : ℝ) < z := (lt_div_iff₀ hlog3).2 (by linarith only [hlogU])
  refine ⟨Nat.ceil_le.mpr hzK, ?_⟩
  exact_mod_cast (show (K : ℝ) < (criticalOddCount h : ℝ) + (r : ℝ) by
    linarith only [hKz, hz])

/-- At a factor-three height cap a critical word has no freedom in its cumulative odd count. -/
theorem shortcutOddCount_eq_criticalOddCount_of_height_cap_three {h x : ℕ} (hx : 0 < x)
    (hcritical : 2 ^ h ≤ shortcutSlope h x) (hcap : shortcutStep^[h] x ≤ 3 * x) :
    shortcutOddCount h x = criticalOddCount h := by
  have h := shortcutOddCount_interval_of_height_cap hx (r := 1) (by decide) hcritical
    (by simpa only [pow_one] using hcap)
  omega

/-- Every parity bit of a critical window at a factor-three cap is the
increment of the mechanical ceiling count. -/
theorem shortcut_not_even_iff_criticalOddCount_increment_of_height_cap_three
    {H x j : ℕ} (hx : 0 < x) (hc : HasCriticalShortcutPrefixes H x)
    (hcap : ∀ t ≤ H, shortcutStep^[t] x ≤ 3 * x) (hj : j < H) :
    ¬ Even (shortcutStep^[j] x) ↔ criticalOddCount (j + 1) = criticalOddCount j + 1 := by
  have h0 := shortcutOddCount_eq_criticalOddCount_of_height_cap_three hx
    (hc j hj.le) (hcap j hj.le)
  have h1 := shortcutOddCount_eq_criticalOddCount_of_height_cap_three hx
    (hc (j + 1) hj) (hcap (j + 1) hj)
  have hs := shortcutOddCount_add j 1 x
  rw [h0, h1] at hs
  simp only [shortcutOddCount, zero_add] at hs
  by_cases he : Even (shortcutStep^[j] x)
  · simp [he] at hs ⊢
    omega
  · simp [he] at hs ⊢
    exact hs

/-- Agreement of the first `h` parities forces agreement modulo `2^h`. -/
theorem shortcut_modEq_of_agreeing_parity {h x y : ℕ}
    (hw : ∀ j < h, Even (shortcutStep^[j] x) ↔ Even (shortcutStep^[j] y)) :
    Nat.ModEq (2 ^ h) x y := by
  induction h generalizing x y with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ h ih =>
    have h₀ : Even x ↔ Even y := by simpa using hw 0 (Nat.zero_lt_succ h)
    have htail := ih (x := shortcutStep x) (y := shortcutStep y) fun j hj => by
      simpa only [iterate_succ_apply] using hw (j + 1) (Nat.succ_lt_succ hj)
    have hm : Nat.ModEq (2 ^ (h + 1)) (2 * shortcutStep x) (2 * shortcutStep y) := by
      simpa only [pow_succ, Nat.mul_comm (2 ^ h) 2] using htail.mul_left' 2
    have hstep (z : ℕ) : 2 * shortcutStep z =
        (if Even z then 1 else 3) * z + (if Even z then 0 else 1) := by
      by_cases hz : Even z
      · have hm := Nat.even_iff.mp hz
        simp [shortcutStep, hz]
        omega
      · have hm : z % 2 ≠ 0 := fun he => hz (Nat.even_iff.mpr he)
        simp [shortcutStep, hz]
        omega
    rw [hstep x, hstep y] at hm
    by_cases he : Even x
    · simpa [he, h₀.mp he] using hm
    · have hny : ¬Even y := fun hy => he (h₀.mpr hy)
      simp only [ite_eq_right he, ite_eq_right hny] at hm
      have hcop : Nat.Coprime (2 ^ (h + 1)) 3 := (by decide : Nat.Coprime 2 3).pow_left _
      exact (Nat.ModEq.add_right_cancel' 1 hm).cancel_left_of_coprime hcop

/-- A fixed-length shortcut parity word, with true recording an even input. -/
def shortcutParityWord (h x : ℕ) : Fin h → Bool :=
  fun j => decide (Even (shortcutStep^[j.val] x))

/-- In one dyadic range, counting possible words is equivalent to counting their starts. -/
theorem card_shortcutParityWord_image_of_lt {h : ℕ} (S : Finset ℕ)
    (hS : ∀ x ∈ S, x < 2 ^ h) : (S.image (shortcutParityWord h)).card = S.card := by
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hm := shortcut_modEq_of_agreeing_parity (h := h) (x := x) (y := y) (fun j hj => by
    have ht := congrFun hxy ⟨j, hj⟩
    simpa [shortcutParityWord] using ht)
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hS x hx), Nat.mod_eq_of_lt (hS y hy)] using hm

#print axioms shortcutOddCount_interval_of_height_cap
#print axioms shortcutOddCount_eq_criticalOddCount_of_height_cap_three
#print axioms shortcut_not_even_iff_criticalOddCount_increment_of_height_cap_three
#print axioms shortcut_modEq_of_agreeing_parity
#print axioms card_shortcutParityWord_image_of_lt

end CollatzConjecture
