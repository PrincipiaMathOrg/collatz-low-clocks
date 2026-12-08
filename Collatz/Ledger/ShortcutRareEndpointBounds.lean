import Collatz.Ledger.ShortcutEndpointHarmonic

namespace CollatzConjecture

open Function

private theorem actual_shortcut_endpoint_pos {x : ℕ} (hx : 0 < x) (m : ℕ) :
    0 < shortcutStep^[m] x := by
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate m x
  rw [← hi]
  exact iterate_collatzStep_pos hx i

theorem shortcut_smallEndpoint_iff_survival {m x X : ℕ} (hx : 0 < x) (hX : 0 < X) :
    2 ^ m * shortcutStep^[m] x ≤ 3 ^ shortcutOddCount m x * X ↔
      (x : ℝ) ≤ shortcutSurvival m x * (X : ℝ) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hyR : (0 : ℝ) < shortcutStep^[m] x := by
    exact_mod_cast actual_shortcut_endpoint_pos hx m
  have hsurv : ((x : ℝ) ≤ shortcutSurvival m x * (X : ℝ)) ↔
      (1 : ℝ) / (X : ℝ) ≤ shortcutSurvival m x / (x : ℝ) := by
    rw [div_le_div_iff₀ hXR hxR, one_mul]
  have hend : ((1 : ℝ) / (X : ℝ) ≤ shortcutSurvival m x / (x : ℝ)) ↔
      (2 : ℝ) ^ m * (shortcutStep^[m] x : ℝ) ≤
        (3 : ℝ) ^ shortcutOddCount m x * (X : ℝ) := by
    rw [shortcutSurvival_div_eq_endpoint m hx, div_div,
      div_le_div_iff₀ hXR (mul_pos (by positivity : 0 < (2 : ℝ) ^ m) hyR), one_mul]
  constructor
  · intro h
    exact hsurv.mpr (hend.mpr (by exact_mod_cast h))
  · intro h
    have hr := hend.mp (hsurv.mp h)
    exact_mod_cast hr

private theorem shortcutIterate_two_pow_mul_eq (a k : ℕ) :
    shortcutStep^[k] (2 ^ k * a) = a := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hshape : (2 : ℕ) ^ (k + 1) * a = 2 * (2 ^ k * a) := by
        rw [pow_succ]
        ring
      have he : Even ((2 : ℕ) ^ (k + 1) * a) := ⟨2 ^ k * a, by rw [hshape]; omega⟩
      have hstep : shortcutStep ((2 : ℕ) ^ (k + 1) * a) = 2 ^ k * a := by
        rw [shortcutStep, ite_eq_left he, hshape]
        omega
      rw [iterate_succ_apply, hstep, ih]

theorem shortcut_high_odd_count_or_low_odd_certificate {m x X R : ℕ} (hx : 0 < x)
    (htest : 2 ^ m * shortcutStep^[m] x ≤ 3 ^ shortcutOddCount m x * X) :
    2 ^ m * R < 3 ^ shortcutOddCount m x * X ∨
      (shortcutStep^[m] x ≤ R ∧ ∃ d ≤ Nat.log2 R,
        Odd (shortcutStep^[m + d] x) ∧ shortcutStep^[m + d] x ≤ R) := by
  by_cases hhigh : 2 ^ m * R < 3 ^ shortcutOddCount m x * X
  · exact Or.inl hhigh
  let y := shortcutStep^[m] x
  have hy : 0 < y := actual_shortcut_endpoint_pos hx m
  have hle : 2 ^ m * y ≤ 2 ^ m * R := htest.trans (Nat.le_of_not_gt hhigh)
  have hyR : y ≤ R := by
    apply Nat.le_of_not_gt
    intro hgt
    exact (Nat.not_lt_of_ge hle) (Nat.mul_lt_mul_of_pos_left hgt (by positivity))
  obtain ⟨d, a, ha, hshape⟩ := Nat.exists_eq_two_pow_mul_odd hy.ne'
  have hd : 2 ^ d ≤ y := by
    rw [hshape]
    simpa only [mul_one] using Nat.mul_le_mul_left (2 ^ d) (show 1 ≤ a from ha.pos)
  have haR : a ≤ R := by
    apply le_trans _ hyR
    rw [hshape]
    have hp : 1 ≤ (2 : ℕ) ^ d := show 0 < (2 : ℕ) ^ d by positivity
    simpa only [one_mul] using Nat.mul_le_mul_right a hp
  have hR : 0 < R := hy.trans_le hyR
  have hhit : shortcutStep^[m + d] x = a := by
    rw [Nat.add_comm m d, iterate_add_apply]
    change shortcutStep^[d] y = a
    rw [hshape, shortcutIterate_two_pow_mul_eq]
  exact Or.inr ⟨hyR, d, (Nat.le_log2 hR.ne').2 (hd.trans hyR), hhit.symm ▸ ha, hhit.symm ▸ haR⟩

private theorem rare_survival_add_mul (m t x : ℕ) :
    shortcutSurvival (m + t) x = shortcutSurvival m x * shortcutSurvival t (shortcutStep^[m] x) := by
  simp only [shortcutSurvival, shortcutPrefixCorrection_add, neg_add_rev, Real.exp_add, mul_comm]

private theorem rare_survival_le_one (m x : ℕ) : shortcutSurvival m x ≤ 1 := by
  have hc : 0 ≤ shortcutPrefixCorrection m x := Finset.sum_nonneg (by
    intro i _
    exact shortcutLogCorrection_nonneg _)
  rw [shortcutSurvival, ← Real.exp_zero]
  exact Real.exp_le_exp.mpr (neg_nonpos.mpr hc)

private theorem rare_survival_antitone {s m : ℕ} (hs : s ≤ m) (x : ℕ) :
    shortcutSurvival m x ≤ shortcutSurvival s x := by
  calc
    shortcutSurvival m x = shortcutSurvival (s + (m - s)) x := by rw [Nat.add_sub_of_le hs]
    _ = shortcutSurvival s x * shortcutSurvival (m - s) (shortcutStep^[s] x) :=
      rare_survival_add_mul _ _ _
    _ ≤ shortcutSurvival s x * 1 :=
      mul_le_mul_of_nonneg_left (rare_survival_le_one _ _) (Real.exp_pos _).le
    _ = shortcutSurvival s x := mul_one _

private theorem rare_survival_two_mul_one (d : ℕ) :
    shortcutSurvival (2 * d) 1 = (3 / 4 : ℝ) ^ d := by
  have htwo : shortcutStep^[2] 1 = 1 := by decide
  have hk : shortcutOddCount 2 1 = 1 := by decide
  have hbase : shortcutSurvival 2 1 = (3 / 4 : ℝ) := by
    simpa only [Nat.cast_one, div_one, htwo, hk, pow_one, show (2 : ℝ) ^ 2 = 4 by norm_num]
      using shortcutSurvival_div_eq_endpoint 2 (n := 1) (by decide)
  induction d with
  | zero => simp [shortcutSurvival, shortcutPrefixCorrection]
  | succ d ih =>
      rw [show 2 * (d + 1) = 2 + 2 * d by omega, rare_survival_add_mul, htwo, hbase, ih, pow_succ]
      ring

theorem shortcut_rare_endpoint_bound_of_hit_one {m x X t d : ℕ} (hx : 0 < x) (hX : 0 < X)
    (ht : t + 2 * d ≤ m) (hone : shortcutStep^[t] x = 1)
    (htest : 2 ^ m * shortcutStep^[m] x ≤ 3 ^ shortcutOddCount m x * X) :
    (x : ℝ) ≤ (3 / 4 : ℝ) ^ d * (X : ℝ) := by
  have hXR : (0 : ℝ) ≤ X := by positivity
  have hrest : 0 ≤ (3 / 4 : ℝ) ^ d := by positivity
  have hsurv : shortcutSurvival m x ≤ (3 / 4 : ℝ) ^ d := calc
    shortcutSurvival m x ≤ shortcutSurvival (t + 2 * d) x := rare_survival_antitone ht x
    _ = shortcutSurvival t x * (3 / 4 : ℝ) ^ d := by
      rw [rare_survival_add_mul, hone, rare_survival_two_mul_one]
    _ ≤ 1 * (3 / 4 : ℝ) ^ d := mul_le_mul_of_nonneg_right (rare_survival_le_one _ _) hrest
    _ = (3 / 4 : ℝ) ^ d := one_mul _
  exact ((shortcut_smallEndpoint_iff_survival hx hX).mp htest).trans
    (mul_le_mul_of_nonneg_right hsurv hXR)

theorem shortcut_not_rareEndpoint_of_early_hit_one {m x b t : ℕ} (hx : 0 < x)
    (ht : t + 5 * b + 10 ≤ m) (hone : shortcutStep^[t] x = 1) :
    ¬ (2 ^ m * shortcutStep^[m] x ≤ 3 ^ shortcutOddCount m x * 2 ^ b) := by
  intro htest
  let B := (b + 2) / 2
  have hclock : t + 2 * (5 * B) ≤ m := by dsimp [B]; omega
  have hbits : b + 1 ≤ 2 * B := by dsimp [B]; omega
  have hstart := shortcut_rare_endpoint_bound_of_hit_one hx (by positivity) hclock hone htest
  have hdecay : (3 / 4 : ℝ) ^ (5 * B) ≤ (1 / 4 : ℝ) ^ B := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have hproduct : (1 / 4 : ℝ) ^ B * (2 : ℝ) ^ (b + 1) ≤ 1 := calc
    (1 / 4 : ℝ) ^ B * (2 : ℝ) ^ (b + 1) ≤ (1 / 4 : ℝ) ^ B * (2 : ℝ) ^ (2 * B) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hbits) (by positivity)
    _ = 1 := by rw [pow_mul, ← mul_pow]; norm_num
  rw [Nat.cast_pow, Nat.cast_ofNat] at hstart
  rw [pow_succ, ← mul_assoc] at hproduct
  have hstart' := hstart.trans (mul_le_mul_of_nonneg_right hdecay (by positivity))
  have hxR : (1 : ℝ) ≤ x := by exact_mod_cast hx
  linarith

end CollatzConjecture
