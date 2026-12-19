import Collatz.Ledger.MixedResiduesMore

/-!
# Tower-core purchase lemmas (n-c1450ad509)

1. Tower identities for the shortcut map `T`: for `s ≥ 1` and `w = 2^{3m} s - 1`,
   `T^{3m} w = 3^{3m} s - 1` and `T^{3m} (9w + 2) = 9·3^{2m} s - 7`
   (`tower_A`, `tower_B`, from `iterate_pow_two_sub_one`, `iterate_eight_sub_seven`).
2. Word map at `-1`: on `ℚ` with `false : x ↦ x/2`, `true : x ↦ (3x+1)/2`,
   `word w (-1) + 1 = N / 2^p` with `N : ℕ`, `N = 0` iff `w` is all-odd, else `N ≥ 2^{p-1}`
   (`word_neg_one`, `dev_eq_zero_iff`, `dev_ge_half`).
3. Price-density bound: for `P = 3^{a₁-b₁} 2^{q₁-p₁} (27/8)^m`, `E = a₁+3m-b₁`, `b₁ ≤ q₁`,
   `D ≥ 1` with `2^{p₁} ∣ D` and (`E < 2 → 3^{2-E} ∣ D`): `P ≥ (9/4) D^{-log₂ 3}`
   (`price_density`).
-/

namespace CollatzConjecture.TowerPurchaseLemmas

open Function

theorem T_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  rw [shortcutStep, if_neg (by rw [Nat.even_iff]; omega)]

theorem T_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  rw [shortcutStep, if_pos (Nat.even_iff.mpr h)]

/-- `T^k (2^k s - 1) = 3^k s - 1` for `s ≥ 1`. -/
theorem iterate_pow_two_sub_one (k : ℕ) : ∀ s : ℕ, 1 ≤ s →
    shortcutStep^[k] (2 ^ k * s - 1) = 3 ^ k * s - 1 := by
  induction k with
  | zero => intro s _; simp
  | succ k ih =>
    intro s hs
    have h2 : 1 ≤ 2 ^ k * s := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hT : shortcutStep (2 ^ (k + 1) * s - 1) = 2 ^ k * (3 * s) - 1 := by
      rw [show 2 ^ (k + 1) * s = 2 * (2 ^ k * s) by ring,
        show 2 ^ k * (3 * s) = 3 * (2 ^ k * s) by ring]
      generalize 2 ^ k * s = N at h2 ⊢
      rw [T_odd (by omega)]; omega
    rw [iterate_succ_apply, hT, ih (3 * s) (by omega), pow_succ]; ring_nf

/-- Three shortcut steps send `8u - 7` to `9u - 7` (`u ≥ 1`). -/
theorem three_steps {u : ℕ} (hu : 1 ≤ u) : shortcutStep^[3] (8 * u - 7) = 9 * u - 7 := by
  simp only [iterate_succ_apply, iterate_zero_apply]
  rw [T_odd (n := 8 * u - 7) (by omega), show (3 * (8 * u - 7) + 1) / 2 = 12 * u - 10 by omega,
    T_even (n := 12 * u - 10) (by omega), show (12 * u - 10) / 2 = 6 * u - 5 by omega,
    T_odd (n := 6 * u - 5) (by omega)]
  omega

/-- `T^{3k} (8^k t - 7) = 9^k t - 7` for `t ≥ 1`. -/
theorem iterate_eight_sub_seven (k : ℕ) : ∀ t : ℕ, 1 ≤ t →
    shortcutStep^[3 * k] (8 ^ k * t - 7) = 9 ^ k * t - 7 := by
  induction k with
  | zero => intro t _; simp
  | succ k ih =>
    intro t ht
    have h8 : 1 ≤ 8 ^ k * t := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [show 3 * (k + 1) = 3 * k + 3 by ring, iterate_add_apply, pow_succ,
      show 8 ^ k * 8 * t = 8 * (8 ^ k * t) by ring, three_steps h8,
      show 9 * (8 ^ k * t) = 8 ^ k * (9 * t) by ring, ih (9 * t) (by omega)]
    ring_nf

theorem tower_A (m s : ℕ) (hs : 1 ≤ s) :
    shortcutStep^[3 * m] (2 ^ (3 * m) * s - 1) = 3 ^ (3 * m) * s - 1 :=
  iterate_pow_two_sub_one (3 * m) s hs

theorem tower_B (m s : ℕ) (hs : 1 ≤ s) :
    shortcutStep^[3 * m] (9 * (2 ^ (3 * m) * s - 1) + 2) = 9 * 3 ^ (2 * m) * s - 7 := by
  rw [show (2 : ℕ) ^ (3 * m) = 8 ^ m by rw [pow_mul]; norm_num]
  have h1 : 1 ≤ 8 ^ m * s := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [show 9 * (8 ^ m * s - 1) + 2 = 8 ^ m * (9 * s) - 7 by
      rw [show 8 ^ m * (9 * s) = 9 * (8 ^ m * s) by ring]; omega,
    iterate_eight_sub_seven m (9 * s) (by omega),
    show (3 : ℕ) ^ (2 * m) = 9 ^ m by rw [pow_mul]; norm_num]
  ring_nf

/-! ### The word map at `-1` -/

/-- The shortcut word map on `ℚ`: `false` halves, `true` is `x ↦ (3x+1)/2`. -/
def word : List Bool → ℚ → ℚ
  | [], x => x
  | b :: w, x => word w (if b then (3 * x + 1) / 2 else x / 2)

/-- The deviation from `-1`: even step `e ↦ (1+e)/2`, odd step `e ↦ 3e/2`. -/
def dev : List Bool → ℚ → ℚ
  | [], e => e
  | b :: w, e => dev w (if b then 3 * e / 2 else (1 + e) / 2)

theorem word_dev (w : List Bool) (e : ℚ) : word w (-1 + e) = -1 + dev w e := by
  induction w generalizing e with
  | nil => rfl
  | cons b w ih =>
    cases b
    · simp only [word, dev, Bool.false_eq_true, ite_false]
      rw [show (-1 + e) / 2 = -1 + (1 + e) / 2 by ring, ih]
    · simp only [word, dev, ite_true]
      rw [show (3 * (-1 + e) + 1) / 2 = -1 + 3 * e / 2 by ring, ih]

/-- `2^p · dev w e` is a natural number when `2^0 · e` is: the numerator `N`. -/
theorem dev_nat (w : List Bool) : ∀ n : ℕ, ∀ j : ℕ,
    ∃ N : ℕ, dev w ((n : ℚ) / 2 ^ j) = N / 2 ^ (j + w.length) := by
  induction w with
  | nil => intro n j; exact ⟨n, by simp [dev]⟩
  | cons b w ih =>
    intro n j
    cases b
    · obtain ⟨N, hN⟩ := ih (2 ^ j + n) (j + 1)
      refine ⟨N, ?_⟩
      simp only [dev, Bool.false_eq_true, ite_false, List.length_cons]
      rw [show (1 + (n : ℚ) / 2 ^ j) / 2 = ((2 ^ j + n : ℕ) : ℚ) / 2 ^ (j + 1) by
        push_cast; field_simp; ring, hN]
      ring_nf
    · obtain ⟨N, hN⟩ := ih (3 * n) (j + 1)
      refine ⟨N, ?_⟩
      simp only [dev, ite_true, List.length_cons]
      rw [show 3 * ((n : ℚ) / 2 ^ j) / 2 = ((3 * n : ℕ) : ℚ) / 2 ^ (j + 1) by
        push_cast; field_simp; ring, hN]
      ring_nf

/-- `word w (-1) + 1 = N / 2^p` with `N` natural. -/
theorem word_neg_one (w : List Bool) :
    ∃ N : ℕ, word w (-1) + 1 = N / 2 ^ w.length := by
  obtain ⟨N, hN⟩ := dev_nat w 0 0
  refine ⟨N, ?_⟩
  have := word_dev w 0
  simp only [add_zero] at this
  rw [this]; simp only [Nat.cast_zero, zero_div, zero_add] at hN; rw [hN]; ring

theorem dev_zero_all_odd (w : List Bool) (h : ∀ b ∈ w, b = true) : dev w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [h b (by simp)]
    simp only [dev, ite_true, mul_zero, zero_div]
    exact ih (fun c hc => h c (by simp [hc]))

theorem dev_nonneg (w : List Bool) : ∀ e : ℚ, 0 ≤ e → 0 ≤ dev w e := by
  induction w with
  | nil => intro e he; exact he
  | cons b w ih =>
    intro e he
    cases b
    · exact ih _ (by simp; linarith)
    · exact ih _ (by simp; linarith)

theorem dev_half (w : List Bool) : ∀ e : ℚ, 1 / 2 ≤ e → 1 / 2 ≤ dev w e := by
  induction w with
  | nil => intro e he; exact he
  | cons b w ih =>
    intro e he
    cases b
    · exact ih _ (by simp; linarith)
    · exact ih _ (by simp; linarith)

/-- After any even letter the deviation is at least `1/2`. -/
theorem dev_ge_half (w : List Bool) (h : false ∈ w) : ∀ e : ℚ, 0 ≤ e → 1 / 2 ≤ dev w e := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    intro e he
    cases b
    · exact dev_half w _ (by simp; linarith)
    · have hw : false ∈ w := by simpa using h
      exact ih hw _ (by simp; linarith)

/-- The numerator vanishes iff the word is all-odd; otherwise it is at least `2^{p-1}`. -/
theorem dev_eq_zero_iff (w : List Bool) : dev w 0 = 0 ↔ ∀ b ∈ w, b = true := by
  refine ⟨fun h b hb => ?_, dev_zero_all_odd w⟩
  by_contra hb'
  have : b = false := by simpa using hb'
  subst this
  have := dev_ge_half w hb 0 le_rfl
  linarith

theorem numerator_ge (w : List Bool) (h : false ∈ w) (N : ℕ)
    (hN : word w (-1) + 1 = N / 2 ^ w.length) : 2 ^ (w.length - 1) ≤ N := by
  have hd := dev_ge_half w h 0 le_rfl
  have := word_dev w 0
  simp only [add_zero] at this
  rw [this, show (-1 + dev w 0 + 1 : ℚ) = dev w 0 by ring] at hN
  rw [hN] at hd
  have hlen : 1 ≤ w.length := List.length_pos_of_mem h
  have h2 : (0 : ℚ) < 2 ^ w.length := by positivity
  rw [le_div_iff₀ h2] at hd
  have : (2 : ℚ) ^ (w.length - 1) ≤ N := by
    rw [show (2 : ℚ) ^ w.length = 2 * 2 ^ (w.length - 1) by
      rw [← pow_succ']; congr 1; omega] at hd
    linarith
  exact_mod_cast this

/-! ### Price-density bound -/

/-- `D ≥ 2^k 3^r` forces `D^{-log₂ 3} ≤ 2^{-k} (2/3)^r`. -/
theorem rpow_bound (k r : ℕ) {D : ℝ} (hD : (2 : ℝ) ^ k * 3 ^ r ≤ D) :
    D ^ (-Real.logb 2 3) ≤ (1 / 2) ^ k * (2 / 3) ^ r := by
  have hc : 1 ≤ Real.logb 2 3 := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < 2 ^ k * 3 ^ r := by positivity
  calc D ^ (-Real.logb 2 3) ≤ ((2 : ℝ) ^ k * 3 ^ r) ^ (-Real.logb 2 3) :=
        Real.rpow_le_rpow_of_nonpos hpos hD (by linarith)
    _ = ((2 : ℝ) ^ Real.logb 2 3) ^ (-(k : ℝ)) * ((3 : ℝ) ^ (-Real.logb 2 3)) ^ (r : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_natCast (3 : ℝ) r, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num)]
        ring_nf
    _ = (1 / 3) ^ k * ((3 : ℝ) ^ (-Real.logb 2 3)) ^ r := by
        rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_neg (by norm_num),
          Real.rpow_natCast, Real.rpow_natCast, one_div, inv_pow]
    _ ≤ (1 / 2) ^ k * (2 / 3) ^ r := by
        apply mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
          (pow_le_pow_left₀ (by positivity) ?_ r) (by positivity) (by positivity)
        calc (3 : ℝ) ^ (-Real.logb 2 3) ≤ 3 ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ ≤ 2 / 3 := by norm_num [Real.rpow_neg_one]

/-- The price-density bound `P ≥ (9/4) D^{-log₂ 3}` of n-c1450ad509 §2 (orientation 1). -/
theorem price_density (a₁ b₁ p₁ q₁ m : ℕ) (D : ℕ) (hb : b₁ ≤ q₁) (hD : 0 < D)
    (h2 : 2 ^ p₁ ∣ D) (h3 : (a₁ : ℤ) + 3 * m - b₁ < 2 →
      3 ^ (2 - ((a₁ : ℤ) + 3 * m - b₁)).toNat ∣ D) :
    9 / 4 * (D : ℝ) ^ (-Real.logb 2 3) ≤
      (3 : ℝ) ^ ((a₁ : ℤ) - b₁) * 2 ^ ((q₁ : ℤ) - p₁) * (27 / 8) ^ m := by
  set E : ℤ := (a₁ : ℤ) + 3 * m - b₁ with hE
  -- `P = 3^E 2^{q₁-p₁-3m} ≥ (3/2)^E 2^{-p₁}`
  have hP : (3 : ℝ) ^ ((a₁ : ℤ) - b₁) * 2 ^ ((q₁ : ℤ) - p₁) * (27 / 8) ^ m =
      3 ^ E * 2 ^ ((q₁ : ℤ) - p₁ - 3 * m) := by
    rw [hE, show (27 / 8 : ℝ) ^ m = 3 ^ ((3 * m : ℕ) : ℤ) * 2 ^ (-((3 * m : ℕ) : ℤ)) by
      rw [zpow_neg, zpow_natCast, zpow_natCast, pow_mul, pow_mul, div_pow]
      norm_num [div_eq_mul_inv],
      show (a₁ : ℤ) + 3 * m - b₁ = ((a₁ : ℤ) - b₁) + ((3 * m : ℕ) : ℤ) by push_cast; ring,
      show (q₁ : ℤ) - p₁ - 3 * m = ((q₁ : ℤ) - p₁) + (-((3 * m : ℕ) : ℤ)) by push_cast; ring,
      zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
    ring
  have hlow : (3 / 2 : ℝ) ^ E * (1 / 2) ^ p₁ ≤
      (3 : ℝ) ^ E * 2 ^ ((q₁ : ℤ) - p₁ - 3 * m) := by
    have : (3 / 2 : ℝ) ^ E * (1 / 2) ^ p₁ = 3 ^ E * 2 ^ (-E - p₁) := by
      rw [div_zpow, one_div, inv_pow, ← zpow_natCast (2 : ℝ) p₁, ← zpow_neg,
        div_eq_mul_inv, ← zpow_neg, mul_assoc, ← zpow_add₀ (by norm_num)]
      ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by rw [hE]; omega)) (by positivity)
  rw [hP]
  refine le_trans ?_ hlow
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  rcases le_or_gt 2 E with hE2 | hE2
  · -- `E ≥ 2`: `(3/2)^E ≥ 9/4` and `D ≥ 2^{p₁}`
    have hpow : (9 / 4 : ℝ) ≤ (3 / 2) ^ E := by
      calc (9 / 4 : ℝ) = (3 / 2) ^ (2 : ℤ) := by norm_num
        _ ≤ (3 / 2) ^ E := zpow_le_zpow_right₀ (by norm_num) hE2
    have hb2 : (2 : ℝ) ^ p₁ * 3 ^ 0 ≤ D := by
      simp only [pow_zero, mul_one]; exact_mod_cast Nat.le_of_dvd hD h2
    have := rpow_bound p₁ 0 hb2
    simp only [pow_zero, mul_one] at this
    calc 9 / 4 * (D : ℝ) ^ (-Real.logb 2 3) ≤ 9 / 4 * (1 / 2) ^ p₁ := by gcongr
      _ ≤ (3 / 2) ^ E * (1 / 2) ^ p₁ := by gcongr
  · -- `E < 2`: `r = 2 - E`, `2^{p₁} 3^r ∣ D`
    set r := (2 - E).toNat with hr
    have hEr : E = 2 - r := by omega
    have hdvd : 2 ^ p₁ * 3 ^ r ∣ D :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.pow _ _ (by norm_num)) h2 (h3 hE2)
    have hb2 : (2 : ℝ) ^ p₁ * 3 ^ r ≤ D := by exact_mod_cast Nat.le_of_dvd hD hdvd
    have hpow : (3 / 2 : ℝ) ^ E = 9 / 4 * (2 / 3) ^ r := by
      rw [hEr, zpow_sub₀ (by norm_num), zpow_natCast, div_eq_mul_inv,
        show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, inv_pow]
      norm_num
    rw [hpow]
    have := rpow_bound p₁ r hb2
    calc 9 / 4 * (D : ℝ) ^ (-Real.logb 2 3) ≤ 9 / 4 * ((1 / 2) ^ p₁ * (2 / 3) ^ r) := by
          gcongr
      _ = 9 / 4 * (2 / 3) ^ r * (1 / 2) ^ p₁ := by ring

end CollatzConjecture.TowerPurchaseLemmas
