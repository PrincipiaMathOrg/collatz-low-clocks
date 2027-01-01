import Mathlib

/-!
# 3-adic lifting the exponent at every level, and the exact trailing-even law

Companion to `IntegralityDepthLTE` (part lean-0a624547e624, which proves the levels `s = 1, 2`:
`3 ∣ 2^E - 1 ↔ E` even, `9 ∣ 2^E - 1 ↔ 6 ∣ E`). Here every level, by an elementary proof
(first-order binomial form, then cubing; no `multiplicity` API):

* `lte_iff` : for `3 ∤ c`, `3^(1+n) ∣ (1 + 3c)^m - 1 ↔ 3^n ∣ m`, i.e. `v₃((1+3c)^m - 1) = 1 + v₃ m`;
* `two_pow_even_lte` : `3^(1+n) ∣ 2^(2m) - 1 ↔ 3^n ∣ m`;
* `three_pow_succ_dvd_iff` : `3^(1+s) ∣ 2^E - 1 ↔ 2·3^s ∣ E` for every `s` and `E`;
* `trailing_ge` : with `U = 2^E - 1`, `E ≥ 1` and `3^(1+s) ∣ U` force `E ≥ 2·3^s`
  (sharp: `E = 2·3^s` attains it). This is the all-`s` form of `trailing_ge_two/six`.
-/

namespace CollatzConjecture.ThreeAdicLTE

theorem pow_first_order (b c n : ℕ) :
    ∃ r, (1 + b * c) ^ n = 1 + b * (n * c + b * r) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r + c * (n * c + b * r), ?_⟩
    rw [pow_succ, hr]
    ring

theorem coprime_pow_form {c w : ℕ} (hc : ¬ 3 ∣ c) (hw : ¬ 3 ∣ w) :
    ∃ d, ¬ 3 ∣ d ∧ (1 + 3 * c) ^ w = 1 + 3 * d := by
  obtain ⟨r, hr⟩ := pow_first_order 3 c w
  refine ⟨w * c + 3 * r, ?_, hr⟩
  have hwc : ¬ 3 ∣ w * c := fun h => (Nat.prime_three.dvd_mul.mp h).elim hw hc
  generalize w * c = X at hwc ⊢
  omega

theorem cube_form {k d : ℕ} (hk : 1 ≤ k) (hd : ¬ 3 ∣ d) :
    ∃ d', ¬ 3 ∣ d' ∧ (1 + 3 ^ k * d) ^ 3 = 1 + 3 ^ (k + 1) * d' := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine ⟨d + 3 * (3 ^ k' * d ^ 2 + 3 ^ (2 * k') * d ^ 3), ?_, by ring⟩
  generalize 3 ^ k' * d ^ 2 + 3 ^ (2 * k') * d ^ 3 = Y
  omega

/-- `(1 + 3c)^(3^v w) = 1 + 3^(1+v) d` with `3 ∤ d`. -/
theorem pow_three_pow_mul {c w : ℕ} (hc : ¬ 3 ∣ c) (hw : ¬ 3 ∣ w) (v : ℕ) :
    ∃ d, ¬ 3 ∣ d ∧ (1 + 3 * c) ^ (3 ^ v * w) = 1 + 3 ^ (1 + v) * d := by
  induction v with
  | zero =>
    obtain ⟨d, hd, h⟩ := coprime_pow_form hc hw
    refine ⟨d, hd, ?_⟩
    rw [pow_zero, one_mul, add_zero, pow_one]
    exact h
  | succ v ih =>
    obtain ⟨d, hd, h⟩ := ih
    obtain ⟨d', hd', h'⟩ := cube_form (k := 1 + v) (by omega) hd
    refine ⟨d', hd', ?_⟩
    rw [show 3 ^ (v + 1) * w = (3 ^ v * w) * 3 by ring, pow_mul, h, h',
      show 1 + v + 1 = 1 + (v + 1) by omega]

theorem exists_three_pow_mul (m : ℕ) : m ≠ 0 → ∃ v w, ¬ 3 ∣ w ∧ m = 3 ^ v * w := by
  refine Nat.strong_induction_on m (fun m ih => ?_)
  intro hm
  by_cases h3 : 3 ∣ m
  · obtain ⟨q, hq⟩ := h3
    have hq0 : q ≠ 0 := by omega
    obtain ⟨v, w, hw, hqw⟩ := ih q (by omega) hq0
    exact ⟨v + 1, w, hw, by rw [hq, hqw]; ring⟩
  · exact ⟨0, m, h3, by simp⟩

theorem three_pow_dvd_iff {a b d : ℕ} (hd : ¬ 3 ∣ d) : 3 ^ a ∣ 3 ^ b * d ↔ a ≤ b := by
  constructor
  · intro h
    have hcop : Nat.Coprime (3 ^ a) d :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr hd).pow_left a
    have h' : 3 ^ a ∣ 3 ^ b := hcop.dvd_of_dvd_mul_right h
    by_contra hlt
    push_neg at hlt
    have h1 : 3 ^ (b + 1) ∣ 3 ^ b := (Nat.pow_dvd_pow 3 (Nat.succ_le_of_lt hlt)).trans h'
    have hpos : 0 < 3 ^ b := pow_pos (by norm_num) b
    have h2 := Nat.le_of_dvd hpos h1
    rw [pow_succ] at h2
    omega
  · intro h
    exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 3 h) d

/-- **LTE at 3.** For `3 ∤ c`: `3^(1+n) ∣ (1 + 3c)^m - 1 ↔ 3^n ∣ m`, for every `m` and `n`. -/
theorem lte_iff {c : ℕ} (hc : ¬ 3 ∣ c) (m n : ℕ) :
    3 ^ (1 + n) ∣ (1 + 3 * c) ^ m - 1 ↔ 3 ^ n ∣ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨v, w, hw, rfl⟩ := exists_three_pow_mul m (by omega)
  obtain ⟨d, hd, h⟩ := pow_three_pow_mul hc hw v
  rw [h, Nat.add_sub_cancel_left, three_pow_dvd_iff hd, three_pow_dvd_iff hw]
  omega

theorem four_pow_lte (m n : ℕ) : 3 ^ (1 + n) ∣ 4 ^ m - 1 ↔ 3 ^ n ∣ m := by
  have h := lte_iff (c := 1) (by norm_num) m n
  rwa [show 1 + 3 * 1 = 4 by norm_num] at h

/-- `v₃(2^(2m) - 1) = 1 + v₃ m`. -/
theorem two_pow_even_lte (m n : ℕ) : 3 ^ (1 + n) ∣ 2 ^ (2 * m) - 1 ↔ 3 ^ n ∣ m := by
  rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
  exact four_pow_lte m n

theorem three_dvd_two_pow_sub_one_iff (E : ℕ) : 3 ∣ 2 ^ E - 1 ↔ Even E := by
  rcases Nat.even_or_odd E with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have h4 : 2 ^ (q + q) % 3 = 1 := by
      rw [← two_mul, pow_mul, Nat.pow_mod]
      norm_num
    constructor
    · intro _
      exact ⟨q, rfl⟩
    · intro _
      generalize 2 ^ (q + q) = X at h4 ⊢
      omega
  · have h2 : 2 ^ (2 * q + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    constructor
    · intro h
      exfalso
      generalize 2 ^ (2 * q + 1) = X at h2 h
      omega
    · intro h
      exact absurd h (Nat.not_even_iff_odd.mpr ⟨q, rfl⟩)

/-- **Exact trailing-even law.** `3^(1+s) ∣ 2^E - 1 ↔ 2·3^s ∣ E`. -/
theorem three_pow_succ_dvd_iff (s E : ℕ) : 3 ^ (1 + s) ∣ 2 ^ E - 1 ↔ 2 * 3 ^ s ∣ E := by
  constructor
  · intro h
    have h3 : 3 ∣ 2 ^ E - 1 := Nat.dvd_trans (dvd_pow_self 3 (by omega : 1 + s ≠ 0)) h
    obtain ⟨q, rfl⟩ := (three_dvd_two_pow_sub_one_iff E).1 h3
    rw [show q + q = 2 * q by ring] at h ⊢
    exact mul_dvd_mul_left 2 ((two_pow_even_lte q s).1 h)
  · rintro ⟨r, rfl⟩
    rw [show 2 * 3 ^ s * r = 2 * (3 ^ s * r) by ring]
    exact (two_pow_even_lte _ s).2 (dvd_mul_right _ _)

/-- `E ≥ 1` trailing evens with `3^(1+s) ∣ 2^E - 1` number at least `2·3^s`. -/
theorem trailing_ge {s E : ℕ} (hE : 1 ≤ E) (h : 3 ^ (1 + s) ∣ 2 ^ E - 1) : 2 * 3 ^ s ≤ E :=
  Nat.le_of_dvd (by omega) ((three_pow_succ_dvd_iff s E).1 h)

/-- The bound is attained at `E = 2·3^s`. -/
theorem trailing_sharp (s : ℕ) : 3 ^ (1 + s) ∣ 2 ^ (2 * 3 ^ s) - 1 :=
  (three_pow_succ_dvd_iff s _).2 dvd_rfl

end CollatzConjecture.ThreeAdicLTE
