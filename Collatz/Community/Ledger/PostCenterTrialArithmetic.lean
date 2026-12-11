import Mathlib

/-!
# Post-center trial: the arithmetic layer of findings n-f21ca99aa2 §2–4

Part lean-ef75721bc2e9. The post-center fair-bit chain is `PostCenterAffineRelation.step`.
What is proved here (all exact, no probability):

* `t_formula`: for `d ≥ 1`, `t_d := ν₂(3^d - 1) = 1 + [2 ∣ d] + ν₂(d)`.
* `T_sum`: with `T_j = t_j + 2`, `∑_{j=1}^m T_j = 3m + ⌊m/2⌋ + (m - s₂(m))`, hence `T_sum_le`:
  `∑_{j=1}^m T_j ≤ (9/2) m` (in the form `2 ∑ ≤ 9 m`) and `≤ 5m`.
* Drift constants with `r = 19/20`, `a = 3/4`: `2^(-a) < 0.595`, `(3/2)^a < 1.356`,
  `[2^(-a) + (3/2)^a]/2 < 1`, `[r 2^(-a) + (3/2)^a / r]/2 < 1`, `2^(-a)(r + 1/r)/2 < 1`,
  `κ = r 2^(-a) < 0.566`.
* `prefactor_127`: the closing step of §4. If `q ≤ 1` and for every natural `R > 4`
  `q ≤ A/R + ((9/2)(R-1)A + B)/n` with `A < 29.116`, `B < 333`, then `q ≤ min 1 (127/√n)`.

Not proved here: the Bellman trial certificates `E N < 25.116` (so `A = 4 + E N < 29.116`) and
`E B₀ < 333`, the Green-function supermartingale, and the excursion bound of §4; they enter
`prefactor_127` as the hypotheses `hA`, `hB`, `hR`.
-/

namespace CollatzConjecture.PostCenterTrialArithmetic

/-! ## The holding constant `t_d = ν₂(3^d - 1)` -/

theorem t_formula (d : ℕ) (hd : 1 ≤ d) :
    multiplicity 2 (3 ^ d - 1) = 1 + (if 2 ∣ d then 1 else 0) + multiplicity 2 d := by
  by_cases he : 2 ∣ d
  · rw [if_pos he]
    have h := padicValNat.pow_two_sub_pow (x := 3) (y := 1) (by norm_num) (by norm_num)
      (by norm_num) (n := d) (by omega) ((even_iff_two_dvd).mpr he)
    rw [one_pow] at h
    have h4 : multiplicity 2 (3 + 1) = 2 := by
      rw [show (3 + 1 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
    have h2 : multiplicity 2 (3 - 1) = 1 := by
      rw [show (3 - 1 : ℕ) = 2 by norm_num, padicValNat.self (by norm_num)]
    rw [h4, h2] at h
    omega
  · rw [if_neg he]
    have hd0 : multiplicity 2 d = 0 := padicValNat.eq_zero_of_not_dvd he
    obtain ⟨k, rfl⟩ : ∃ k, d = 2 * k + 1 := ⟨d / 2, by omega⟩
    have h9 : (3 ^ 2) ^ k % 4 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have h3 : 3 ^ (2 * k + 1) % 4 = 3 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, h9]
    have hpos : 1 ≤ 3 ^ (2 * k + 1) := Nat.one_le_pow _ _ (by norm_num)
    obtain ⟨q, hq⟩ : ∃ q, 3 ^ (2 * k + 1) - 1 = 2 * (2 * q + 1) := by
      generalize 3 ^ (2 * k + 1) = x at h3 hpos ⊢
      exact ⟨(x - 1) / 4, by omega⟩
    rw [hq, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num),
      padicValNat.eq_zero_of_not_dvd (by omega), hd0]

/-! ## The sum of the holding bounds `T_j = t_j + 2` -/

/-- `T_j = 3 + [2 ∣ j] + ν₂(j)`, which equals `t_j + 2` for `j ≥ 1` by `t_formula`. -/
noncomputable def Tj (j : ℕ) : ℕ := 3 + (if 2 ∣ j then 1 else 0) + multiplicity 2 j

theorem Tj_eq (j : ℕ) (hj : 1 ≤ j) : Tj j = multiplicity 2 (3 ^ j - 1) + 2 := by
  rw [t_formula j hj, Tj]; omega

lemma evens_sum (m : ℕ) : ∑ j ∈ Finset.Icc 1 m, (if 2 ∣ j then 1 else 0) = m / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    by_cases h : 2 ∣ m + 1
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega

lemma val_sum (m : ℕ) : ∑ j ∈ Finset.Icc 1 m, multiplicity 2 j = multiplicity 2 m.factorial := by
  induction m with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.factorial_zero]
    exact (multiplicity_eq_zero_of_not_dvd (by norm_num)).symm
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero m)]
    ring

lemma val_factorial (m : ℕ) : multiplicity 2 m.factorial = m - (Nat.digits 2 m).sum := by
  have h := Nat.prime_two.sub_one_mul_multiplicity_factorial (n := m)
  simpa using h

theorem T_sum (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, Tj j = 3 * m + m / 2 + (m - (Nat.digits 2 m).sum) := by
  unfold Tj
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, evens_sum, val_sum, val_factorial]
  simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  omega

theorem T_sum_le (m : ℕ) : 2 * ∑ j ∈ Finset.Icc 1 m, Tj j ≤ 9 * m ∧
    ∑ j ∈ Finset.Icc 1 m, Tj j ≤ 5 * m := by
  rw [T_sum]; omega

/-! ## Drift constants, `r = 19/20`, `a = 3/4` -/

lemma rpow34_sq (x : ℝ) (hx : 0 ≤ x) : (x ^ ((3 : ℝ) / 4)) ^ 4 = x ^ 3 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast]; norm_num

lemma rpow34_lt (x c : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ^ 3 < c ^ 4) :
    x ^ ((3 : ℝ) / 4) < c := by
  by_contra hle
  push_neg at hle
  have := pow_le_pow_left₀ hc hle 4
  rw [rpow34_sq x hx] at this
  linarith

lemma lt_rpow34 (x c : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ c) (h : c ^ 4 < x ^ 3) :
    c < x ^ ((3 : ℝ) / 4) := by
  by_contra hle
  push_neg at hle
  have := pow_le_pow_left₀ (Real.rpow_nonneg hx _) hle 4
  rw [rpow34_sq x hx] at this
  linarith

/-- `2^(3/4) > 1.681`, so `2^(-3/4) < 0.595`. -/
theorem two_pow_gt : (1.681 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / 4) :=
  lt_rpow34 2 1.681 (by norm_num) (by norm_num) (by norm_num)

theorem half_pow_lt : (2 : ℝ) ^ (-((3 : ℝ) / 4)) < 0.595 := by
  rw [Real.rpow_neg (by norm_num)]
  have hp := two_pow_gt
  rw [inv_eq_one_div, div_lt_iff₀ (by linarith)]
  nlinarith

theorem half_pow_pos : 0 < (2 : ℝ) ^ (-((3 : ℝ) / 4)) := Real.rpow_pos_of_pos (by norm_num) _

theorem three_half_pow_lt : ((3 : ℝ) / 2) ^ ((3 : ℝ) / 4) < 1.356 :=
  rpow34_lt (3 / 2) 1.356 (by norm_num) (by norm_num) (by norm_num)

theorem three_half_pow_pos : 0 < ((3 : ℝ) / 2) ^ ((3 : ℝ) / 4) :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Same-exponent bit: multiplicative mean `< 1`. -/
theorem same_exponent_mean :
    ((2 : ℝ) ^ (-((3 : ℝ) / 4)) + ((3 : ℝ) / 2) ^ ((3 : ℝ) / 4)) / 2 < 1 := by
  have := half_pow_lt; have := three_half_pow_lt; linarith

/-- Mismatch bit with weight `r^d`, `r = 19/20`: multiplicative mean `< 1`. -/
theorem mismatch_mean :
    ((19 / 20 : ℝ) * (2 : ℝ) ^ (-((3 : ℝ) / 4)) + ((3 : ℝ) / 2) ^ ((3 : ℝ) / 4) / (19 / 20)) / 2
      < 1 := by
  have := half_pow_lt; have := three_half_pow_lt; linarith

/-- Weighted additive term: `2^(-a)(r + 1/r)/2 < 1`. -/
theorem additive_weight :
    (2 : ℝ) ^ (-((3 : ℝ) / 4)) * ((19 / 20 : ℝ) + 1 / (19 / 20)) / 2 < 1 := by
  have := half_pow_lt; have := half_pow_pos; nlinarith

/-- The zero-exponent contraction `κ = r 2^(-a) < 0.566`. -/
theorem kappa_lt : (19 / 20 : ℝ) * (2 : ℝ) ^ (-((3 : ℝ) / 4)) < 0.566 := by
  have := half_pow_lt; linarith

/-! ## The closing step of §4: the uniform prefactor 127 -/

theorem sqrt_nine_halves_lt : Real.sqrt (9 / 2) < 2.1214 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem prefactor_127 (n A B q : ℝ) (hn : 0 < n) (hA0 : 0 ≤ A) (hA : A < 29.116)
    (hB0 : 0 ≤ B) (hB : B < 333) (hq1 : q ≤ 1)
    (hR : ∀ R : ℕ, 4 < R → q ≤ A / R + ((9 / 2) * ((R : ℝ) - 1) * A + B) / n) :
    q ≤ min 1 (127 / Real.sqrt n) := by
  refine le_min hq1 ?_
  set t := Real.sqrt n with ht
  have tpos : 0 < t := Real.sqrt_pos.mpr hn
  have tsq : t * t = n := Real.mul_self_sqrt hn.le
  by_cases small : t ≤ 127
  · calc q ≤ 1 := hq1
      _ ≤ 127 / t := by rw [le_div_iff₀ tpos]; linarith
  push_neg at small
  set c := Real.sqrt (9 / 2) with hc
  have cpos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have csq : c * c = 9 / 2 := Real.mul_self_sqrt (by norm_num)
  have clt : c < 2.1214 := sqrt_nine_halves_lt
  set s := t / c with hs
  have spos : 0 < s := div_pos tpos cpos
  have sbig : 59 < s := by
    rw [hs, lt_div_iff₀ cpos]; nlinarith
  set R := ⌈s⌉₊ with hRdef
  have Rge : s ≤ (R : ℝ) := Nat.le_ceil s
  have Rlt : (R : ℝ) < s + 1 := Nat.ceil_lt_add_one spos.le
  have R4 : 4 < R := by
    have : (4 : ℝ) < R := by linarith
    exact_mod_cast this
  have h1 := hR R R4
  have e1 : A / R ≤ A / s := div_le_div_of_nonneg_left hA0 spos Rge
  have e2 : ((9 / 2) * ((R : ℝ) - 1) * A + B) / n ≤ ((9 / 2) * s * A + B) / n := by
    apply div_le_div_of_nonneg_right _ hn.le
    nlinarith
  have key : A / s + ((9 / 2) * s * A + B) / n = (2 * A * c + B / t) / t := by
    rw [hs, ← tsq, ← csq]
    field_simp
    ring
  have hBt : B / t < 333 / 127 := by
    rw [div_lt_div_iff₀ tpos (by norm_num)]; nlinarith
  have hAc : A * c ≤ 29.116 * 2.1214 := mul_le_mul hA.le clt.le cpos.le (by norm_num)
  have num : 2 * A * c + B / t ≤ 127 := by nlinarith
  calc q ≤ A / R + ((9 / 2) * ((R : ℝ) - 1) * A + B) / n := h1
    _ ≤ A / s + ((9 / 2) * s * A + B) / n := add_le_add e1 e2
    _ = (2 * A * c + B / t) / t := key
    _ ≤ 127 / t := div_le_div_of_nonneg_right num tpos.le

end CollatzConjecture.PostCenterTrialArithmetic
