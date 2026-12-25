import Mathlib

/-!
# Two-level cycles: the spacing certificate `‖ℓ log₂3‖ > 1/20000` for `ℓ ≤ 900` (part 29, §4)

n-87a4d9ef0f, §4 takes `L = 900` and needs the distance from `ℓβ` (`β = log₂ 3`) to the nearest
integer to exceed `1/20000` for `ℓ = 1, …, 900`. Here this is proved from the two continued
fraction convergents `176251/111202 < β < 301994/190537` (kernel-checked: `2^176251 < 3^111202`
and `3^190537 < 2^301994`), followed by an exact integer check of all 900 multiples
(`chk_all`). The result is `spacing`: `1/20000 < |ℓβ - m|` for every integer `m`. The minimum
over `ℓ ≤ 900` is about `6.3·10⁻⁵`.
-/

namespace CollatzConjecture.TwoLevelSpacing

theorem lo_bound {p q : ℕ} (hq : 0 < q) (h : 2 ^ p < 3 ^ q) : (p : ℝ) / q < Real.logb 2 3 := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  by_contra hc
  have hc' := not_lt.1 hc
  have h1 : (3 : ℝ) ^ q ≤ ((2 : ℝ) ^ ((p : ℝ) / q)) ^ q := pow_le_pow_left₀ (by norm_num) hc' q
  have h2 : ((2 : ℝ) ^ ((p : ℝ) / q)) ^ q = 2 ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hq.ne'), Real.rpow_natCast]
  have h3 : ((2 ^ p : ℕ) : ℝ) < ((3 ^ q : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h3
  linarith

theorem hi_bound {p q : ℕ} (hq : 0 < q) (h : 3 ^ q < 2 ^ p) : Real.logb 2 3 < (p : ℝ) / q := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  by_contra hc
  have hc' := not_lt.1 hc
  have h1 : ((2 : ℝ) ^ ((p : ℝ) / q)) ^ q ≤ (3 : ℝ) ^ q := pow_le_pow_left₀ (by positivity) hc' q
  have h2 : ((2 : ℝ) ^ ((p : ℝ) / q)) ^ q = 2 ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hq.ne'), Real.rpow_natCast]
  have h3 : ((3 ^ q : ℕ) : ℝ) < ((2 ^ p : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h3
  linarith

theorem pow_lo : 2 ^ 176251 < 3 ^ 111202 := by decide +kernel

theorem pow_hi : 3 ^ 190537 < 2 ^ 301994 := by decide +kernel

theorem beta_bounds :
    (176251 : ℝ) / 111202 < Real.logb 2 3 ∧ Real.logb 2 3 < (301994 : ℝ) / 190537 := by
  have h1 := lo_bound (p := 176251) (q := 111202) (by norm_num) pow_lo
  have h2 := hi_bound (p := 301994) (q := 190537) (by norm_num) pow_hi
  push_cast at h1 h2
  exact ⟨h1, h2⟩

/-- `n = ⌊ℓ·176251/111202⌋` is also `⌊ℓ·301994/190537⌋`, and both ends stay `1/20000` away. -/
def chk (l : ℕ) : Bool :=
  let n : ℤ := ((l : ℤ) * 176251) / 111202
  decide (((l : ℤ) * 301994) / 190537 = n) &&
    decide (111202 < 20000 * ((l : ℤ) * 176251 - n * 111202)) &&
    decide (190537 < 20000 * ((n + 1) * 190537 - (l : ℤ) * 301994))

theorem chk_all : (List.range' 1 900).all chk = true := by decide +kernel

theorem spacing_of_bounds (β : ℝ) (hlo : (176251 : ℝ) / 111202 < β)
    (hhi : β < (301994 : ℝ) / 190537) {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 900) (m : ℤ) :
    1 / 20000 < |(l : ℝ) * β - m| := by
  have hc : chk l = true :=
    List.all_eq_true.1 chk_all l (List.mem_range'_1.2 ⟨hl1, by omega⟩)
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨_, h1⟩, h2⟩ := hc
  generalize ((l : ℤ) * 176251) / 111202 = n at h1 h2
  have h1r : (111202 : ℝ) < 20000 * ((l : ℝ) * 176251 - n * 111202) := by exact_mod_cast h1
  have h2r : (190537 : ℝ) < 20000 * ((n + 1) * 190537 - (l : ℝ) * 301994) := by exact_mod_cast h2
  have hl : (0 : ℝ) < l := Nat.cast_pos.2 (by omega)
  have a1 : (l : ℝ) * (176251 / 111202) < l * β := mul_lt_mul_of_pos_left hlo hl
  have a2 : (l : ℝ) * β < l * (301994 / 190537) := mul_lt_mul_of_pos_left hhi hl
  rcases le_or_gt m n with hm | hm
  · have hm' : (m : ℝ) ≤ n := by exact_mod_cast hm
    rw [abs_of_pos (by linarith)]
    linarith
  · have hm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hm
    rw [abs_of_neg (by linarith)]
    linarith

theorem spacing {l : ℕ} (hl1 : 1 ≤ l) (hl2 : l ≤ 900) (m : ℤ) :
    1 / 20000 < |(l : ℝ) * Real.logb 2 3 - m| :=
  spacing_of_bounds _ beta_bounds.1 beta_bounds.2 hl1 hl2 m

end CollatzConjecture.TwoLevelSpacing
