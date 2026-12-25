import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.AlignedBlockScale2R600

/-!
# Aligned blocks: unequal affine coefficients cannot meet (r = 600)

Support for the part lean-74fca00539ef (note n-b7df0be760, "four-arm nonmeeting",
unequal-coefficient case). With `T = shortcutStep` and `o = shortcutOddCount i x`:

* `iterate_window`: `3^o x ≤ 2^i T^i x` and `2^i T^i x + 2^i ≤ 3^o x + 3^i`.
* `meet_coeff_eq`: let two starts be affine in a common `B`, `s = α B + β` with `|β| ≤ β̄`,
  and let both clocks be at most `M`. Suppose unequal `B`-coefficients
  `coeff α i s = α 3^o/2^i` differ by at least `G`, and `(2β̄+1)(3/2)^M < G B`. Then a
  meeting `T^i₁ s₁ = T^i₂ s₂` forces equal coefficients.
* `gap_of_ratio`: suppose `κ₁ 2^q = κ₂ 3^p` or `κ₁ 3^p = κ₂ 2^q`, with `p ≤ 1749` and
  `κ₂ > 0`. If `κ₁ ≠ κ₂`, then `|κ₁ - κ₂| ≥ κ₂ / 111936`. The case `p ≥ 1` uses the landed
  second scale test `AlignedBlock.scale2_r600`; the case `p = 0` is direct.
* `meet_coeff_eq_r600`: the r = 600 instance. Take clocks `≤ 1749`, `|β| ≤ 3`,
  `B ≥ 2^1072` and a second coefficient `≥ 1/K` with `K = 196609`. If the two coefficients
  have such a ratio, a meeting forces equal coefficients.

Instance data are explicit hypotheses: the 73 rays, the affine representations of
`B, c, X, Y` in `B`, the bound `B ≥ 2^(183+r+ℓ) = 2^1072`, the upper-coefficient floor
`1/K` and the ratio form. The equal-coefficient case is not done here; it needs
`AlignedBlock.pow_three_two_inj` together with the normalized-intercept argument.
-/

namespace CollatzConjecture.AlignedBlockNonmeet
open Function

theorem oddCount_le (i : ℕ) : ∀ x : ℕ, shortcutOddCount i x ≤ i := by
  induction i with
  | zero => intro x; simp [shortcutOddCount]
  | succ i ih =>
    intro x
    rw [shortcutOddCount_succ_mod]
    have := ih (shortcutStep x)
    have : x % 2 ≤ 1 := by omega
    omega

theorem iterate_window (i : ℕ) : ∀ x : ℕ,
    3 ^ shortcutOddCount i x * x ≤ 2 ^ i * shortcutStep^[i] x ∧
    2 ^ i * shortcutStep^[i] x + 2 ^ i ≤ 3 ^ shortcutOddCount i x * x + 3 ^ i := by
  induction i with
  | zero => intro x; simp [shortcutOddCount]
  | succ i ih =>
    intro x
    rw [shortcutOddCount_succ_mod, iterate_succ_apply]
    set y := shortcutStep x with hydef
    obtain ⟨h1, h2⟩ := ih y
    have hle := oddCount_le i y
    set o := shortcutOddCount i y
    set V := shortcutStep^[i] y
    have h3 : 3 ^ o ≤ 3 ^ i := Nat.pow_le_pow_right (by norm_num) hle
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have hy : y * 2 = x := by
        rw [hydef, shortcutStep_of_mod_two_eq_zero h]; omega
      rw [h, Nat.add_zero, pow_succ, pow_succ, ← hy]
      constructor
      · calc 3 ^ o * (y * 2) = 2 * (3 ^ o * y) := by ring
          _ ≤ 2 * (2 ^ i * V) := Nat.mul_le_mul_left 2 h1
          _ = 2 ^ i * 2 * V := by ring
      · calc 2 ^ i * 2 * V + 2 ^ i * 2 = 2 * (2 ^ i * V + 2 ^ i) := by ring
          _ ≤ 2 * (3 ^ o * y + 3 ^ i) := Nat.mul_le_mul_left 2 h2
          _ = 3 ^ o * (y * 2) + 3 ^ i * 2 := by ring
          _ ≤ 3 ^ o * (y * 2) + 3 ^ i * 3 := by
            apply Nat.add_le_add_left; omega
    · have hy : y * 2 = 3 * x + 1 := by
        rw [hydef, shortcutStep_of_mod_two_eq_one h]; omega
      rw [h, pow_succ, pow_succ, pow_succ]
      constructor
      · calc 3 ^ o * 3 * x = 3 ^ o * (3 * x) := by ring
          _ ≤ 3 ^ o * (3 * x + 1) := Nat.mul_le_mul_left _ (by omega)
          _ = 3 ^ o * (y * 2) := by rw [hy]
          _ = 2 * (3 ^ o * y) := by ring
          _ ≤ 2 * (2 ^ i * V) := Nat.mul_le_mul_left 2 h1
          _ = 2 ^ i * 2 * V := by ring
      · calc 2 ^ i * 2 * V + 2 ^ i * 2 = 2 * (2 ^ i * V + 2 ^ i) := by ring
          _ ≤ 2 * (3 ^ o * y + 3 ^ i) := Nat.mul_le_mul_left 2 h2
          _ = 3 ^ o * (y * 2) + 2 * 3 ^ i := by ring
          _ = 3 ^ o * (3 * x + 1) + 2 * 3 ^ i := by rw [hy]
          _ = 3 ^ o * 3 * x + (3 ^ o + 2 * 3 ^ i) := by ring
          _ ≤ 3 ^ o * 3 * x + 3 ^ i * 3 := by
            apply Nat.add_le_add_left; omega

/-- The `ℚ` form: `T^i x = (3^o/2^i) x + e` with `0 ≤ e ≤ (3/2)^i - 1`. -/
theorem iterate_rat (i x : ℕ) :
    ∃ e : ℚ, 0 ≤ e ∧ e ≤ (3 / 2 : ℚ) ^ i - 1 ∧
      (shortcutStep^[i] x : ℚ) = (3 : ℚ) ^ shortcutOddCount i x / 2 ^ i * x + e := by
  obtain ⟨h1, h2⟩ := iterate_window i x
  have c1 : ((3 ^ shortcutOddCount i x * x : ℕ) : ℚ) ≤
      ((2 ^ i * shortcutStep^[i] x : ℕ) : ℚ) := by
    exact_mod_cast h1
  have c2 : ((2 ^ i * shortcutStep^[i] x + 2 ^ i : ℕ) : ℚ) ≤
      ((3 ^ shortcutOddCount i x * x + 3 ^ i : ℕ) : ℚ) := by
    exact_mod_cast h2
  push_cast at c1 c2
  have hp : (0 : ℚ) < 2 ^ i := by positivity
  have key : (shortcutStep^[i] x : ℚ) - (3 : ℚ) ^ shortcutOddCount i x / 2 ^ i * x =
      (2 ^ i * (shortcutStep^[i] x : ℚ) - 3 ^ shortcutOddCount i x * x) / 2 ^ i := by
    field_simp
  refine ⟨(shortcutStep^[i] x : ℚ) - (3 : ℚ) ^ shortcutOddCount i x / 2 ^ i * x, ?_, ?_,
    by ring⟩
  · rw [key]
    apply div_nonneg _ hp.le
    linarith
  · have key2 : (3 / 2 : ℚ) ^ i - 1 = (3 ^ i - 2 ^ i) / 2 ^ i := by
      rw [div_pow]; field_simp
    rw [key, key2]
    apply div_le_div_of_nonneg_right _ hp.le
    linarith

theorem coeff_le (i x : ℕ) : (3 : ℚ) ^ shortcutOddCount i x / 2 ^ i ≤ (3 / 2 : ℚ) ^ i := by
  rw [div_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (oddCount_le i x)

/-- The `B`-coefficient of `T^i s` when `s = α B + β`. -/
def coeff (α : ℚ) (i x : ℕ) : ℚ := α * ((3 : ℚ) ^ shortcutOddCount i x / 2 ^ i)

/-- **Abstract nonmeeting.** Unequal coefficients separated by `G` cannot meet at scale `B`. -/
theorem meet_coeff_eq {s₁ s₂ i₁ i₂ M : ℕ} {B α₁ α₂ β₁ β₂ βb G : ℚ}
    (hs₁ : (s₁ : ℚ) = α₁ * B + β₁) (hs₂ : (s₂ : ℚ) = α₂ * B + β₂)
    (hb₁ : |β₁| ≤ βb) (hb₂ : |β₂| ≤ βb) (hi₁ : i₁ ≤ M) (hi₂ : i₂ ≤ M) (hB : 0 < B)
    (hgap : coeff α₁ i₁ s₁ ≠ coeff α₂ i₂ s₂ → G ≤ |coeff α₁ i₁ s₁ - coeff α₂ i₂ s₂|)
    (hscale : (2 * βb + 1) * (3 / 2 : ℚ) ^ M < G * B)
    (meet : shortcutStep^[i₁] s₁ = shortcutStep^[i₂] s₂) :
    coeff α₁ i₁ s₁ = coeff α₂ i₂ s₂ := by
  by_contra hne
  have hg := hgap hne
  obtain ⟨e₁, he₁0, he₁1, hT₁⟩ := iterate_rat i₁ s₁
  obtain ⟨e₂, he₂0, he₂1, hT₂⟩ := iterate_rat i₂ s₂
  have hm : (shortcutStep^[i₁] s₁ : ℚ) = shortcutStep^[i₂] s₂ := by exact_mod_cast meet
  have hc₁ := coeff_le i₁ s₁
  have hc₂ := coeff_le i₂ s₂
  have hc₁0 : 0 ≤ (3 : ℚ) ^ shortcutOddCount i₁ s₁ / 2 ^ i₁ := by positivity
  have hc₂0 : 0 ≤ (3 : ℚ) ^ shortcutOddCount i₂ s₂ / 2 ^ i₂ := by positivity
  have hE₁ : (3 / 2 : ℚ) ^ i₁ ≤ (3 / 2) ^ M := pow_le_pow_right₀ (by norm_num) hi₁
  have hE₂ : (3 / 2 : ℚ) ^ i₂ ≤ (3 / 2) ^ M := pow_le_pow_right₀ (by norm_num) hi₂
  unfold coeff at hne hg
  rw [hs₁] at hT₁
  rw [hs₂] at hT₂
  generalize (3 : ℚ) ^ shortcutOddCount i₁ s₁ / 2 ^ i₁ = c₁ at hT₁ hc₁ hc₁0 hg hne
  generalize (3 : ℚ) ^ shortcutOddCount i₂ s₂ / 2 ^ i₂ = c₂ at hT₂ hc₂ hc₂0 hg hne
  generalize (shortcutStep^[i₁] s₁ : ℚ) = T₁ at hT₁ hm
  generalize (shortcutStep^[i₂] s₂ : ℚ) = T₂ at hT₂ hm
  have key : (α₁ * c₁ - α₂ * c₂) * B = c₂ * β₂ - c₁ * β₁ + e₂ - e₁ := by
    linear_combination hT₂ - hT₁ + hm
  have hP : (0 : ℚ) ≤ (3 / 2) ^ M := by positivity
  have hcb₁ : |c₁ * β₁| ≤ (3 / 2) ^ M * βb := by
    rw [abs_mul, abs_of_nonneg hc₁0]
    exact mul_le_mul (hc₁.trans hE₁) hb₁ (abs_nonneg _) hP
  have hcb₂ : |c₂ * β₂| ≤ (3 / 2) ^ M * βb := by
    rw [abs_mul, abs_of_nonneg hc₂0]
    exact mul_le_mul (hc₂.trans hE₂) hb₂ (abs_nonneg _) hP
  obtain ⟨l1, u1⟩ := abs_le.mp hcb₁
  obtain ⟨l2, u2⟩ := abs_le.mp hcb₂
  have hlt : |c₂ * β₂ - c₁ * β₁ + e₂ - e₁| < G * B := by
    rw [abs_lt]; constructor <;> nlinarith
  have heq : |α₁ * c₁ - α₂ * c₂| * B = |c₂ * β₂ - c₁ * β₁ + e₂ - e₁| := by
    rw [← key, abs_mul, abs_of_pos hB]
  have hGB : G * B ≤ |α₁ * c₁ - α₂ * c₂| * B := mul_le_mul_of_nonneg_right hg hB.le
  linarith

/-- Separation of `3^p` from `2^q` for `p ≤ 1749`, including `p = 0`. -/
theorem sep_nat {p q : ℕ} (hp : p ≤ 1749) (hne : 3 ^ p ≠ 2 ^ q) :
    max (3 ^ p) (2 ^ q) ≤ 111936 * Nat.dist (3 ^ p) (2 ^ q) := by
  rcases Nat.eq_zero_or_pos p with h0 | h0
  · subst h0
    have hq : 2 ≤ 2 ^ q := by
      rcases Nat.eq_zero_or_pos q with hq | hq
      · subst hq; simp at hne
      · calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
    rw [pow_zero, max_eq_right (by omega)]
    unfold Nat.dist
    omega
  · exact AlignedBlock.scale2_r600 h0 hp

theorem sep_rat {p q : ℕ} (hp : p ≤ 1749) (hne : (3 : ℚ) ^ p ≠ 2 ^ q) :
    (3 : ℚ) ^ p ≤ 111936 * |(3 : ℚ) ^ p - 2 ^ q| ∧
      (2 : ℚ) ^ q ≤ 111936 * |(3 : ℚ) ^ p - 2 ^ q| := by
  have hne' : 3 ^ p ≠ 2 ^ q := by
    intro h; apply hne; exact_mod_cast h
  have hn := sep_nat hp hne'
  have hm1 : 3 ^ p ≤ 111936 * Nat.dist (3 ^ p) (2 ^ q) := le_trans (le_max_left _ _) hn
  have hm2 : 2 ^ q ≤ 111936 * Nat.dist (3 ^ p) (2 ^ q) := le_trans (le_max_right _ _) hn
  rcases le_total (3 ^ p) (2 ^ q) with h | h
  · have hd : Nat.dist (3 ^ p) (2 ^ q) = 2 ^ q - 3 ^ p := by unfold Nat.dist; omega
    rw [hd] at hm1 hm2
    have hh : (3 : ℚ) ^ p ≤ 2 ^ q := by exact_mod_cast h
    have c1 : ((3 ^ p : ℕ) : ℚ) ≤ ((111936 * (2 ^ q - 3 ^ p) : ℕ) : ℚ) := by exact_mod_cast hm1
    have c2 : ((2 ^ q : ℕ) : ℚ) ≤ ((111936 * (2 ^ q - 3 ^ p) : ℕ) : ℚ) := by exact_mod_cast hm2
    push_cast [Nat.cast_sub h] at c1 c2
    rw [abs_of_nonpos (by linarith)]
    constructor <;> linarith
  · have hd : Nat.dist (3 ^ p) (2 ^ q) = 3 ^ p - 2 ^ q := by unfold Nat.dist; omega
    rw [hd] at hm1 hm2
    have hh : (2 : ℚ) ^ q ≤ 3 ^ p := by exact_mod_cast h
    have c1 : ((3 ^ p : ℕ) : ℚ) ≤ ((111936 * (3 ^ p - 2 ^ q) : ℕ) : ℚ) := by exact_mod_cast hm1
    have c2 : ((2 ^ q : ℕ) : ℚ) ≤ ((111936 * (3 ^ p - 2 ^ q) : ℕ) : ℚ) := by exact_mod_cast hm2
    push_cast [Nat.cast_sub h] at c1 c2
    rw [abs_of_nonneg (by linarith)]
    constructor <;> linarith

/-- A ratio `b/a` with `a ≤ Q |a - b|` keeps two coefficients `κ₂/Q` apart. -/
theorem gap_core {κ₁ κ₂ a b Q : ℚ} (h₂ : 0 < κ₂) (ha : 0 < a) (hQ : 0 < Q)
    (hab : κ₁ * a = κ₂ * b) (hsep : a ≤ Q * |a - b|) : κ₂ / Q ≤ |κ₁ - κ₂| := by
  have h0 : (κ₁ - κ₂) * a = κ₂ * (b - a) := by linear_combination hab
  have h : |κ₁ - κ₂| * a = κ₂ * |a - b| := by
    rw [← abs_of_pos ha, ← abs_mul, h0, abs_mul, abs_of_pos h₂, abs_of_pos ha, abs_sub_comm]
  rw [div_le_iff₀ hQ]
  have hle : κ₂ * a ≤ (|κ₁ - κ₂| * Q) * a := by
    calc κ₂ * a ≤ κ₂ * (Q * |a - b|) := mul_le_mul_of_nonneg_left hsep h₂.le
      _ = (|κ₁ - κ₂| * Q) * a := by linear_combination (-Q) * h
  exact le_of_mul_le_mul_right hle ha

/-- **Coefficient gap at r = 600.** -/
theorem gap_of_ratio {κ₁ κ₂ : ℚ} {p q : ℕ} (h₂ : 0 < κ₂) (hp : p ≤ 1749)
    (hr : κ₁ * 2 ^ q = κ₂ * 3 ^ p ∨ κ₁ * 3 ^ p = κ₂ * 2 ^ q) (hne : κ₁ ≠ κ₂) :
    κ₂ / 111936 ≤ |κ₁ - κ₂| := by
  have hpq : (3 : ℚ) ^ p ≠ 2 ^ q := by
    intro h
    apply hne
    rcases hr with hr | hr
    · rw [h] at hr
      exact mul_right_cancel₀ (by positivity) hr
    · rw [h] at hr
      exact mul_right_cancel₀ (by positivity) hr
  obtain ⟨s1, s2⟩ := sep_rat hp hpq
  rcases hr with hr | hr
  · refine gap_core h₂ (by positivity) (by norm_num) hr ?_
    rw [abs_sub_comm]; exact s2
  · exact gap_core h₂ (by positivity) (by norm_num) hr s1

set_option exponentiation.threshold 4000 in
theorem scale_r600 : (2 * (3 : ℚ) + 1) * (3 / 2) ^ 1749 < (1 / 196609 / 111936) * 2 ^ 1072 := by
  norm_num

/-- **r = 600 nonmeeting, unequal-coefficient case.** Instance facts are hypotheses. -/
theorem meet_coeff_eq_r600 {s₁ s₂ i₁ i₂ p q : ℕ} {B α₁ α₂ β₁ β₂ : ℚ}
    (hs₁ : (s₁ : ℚ) = α₁ * B + β₁) (hs₂ : (s₂ : ℚ) = α₂ * B + β₂)
    (hb₁ : |β₁| ≤ 3) (hb₂ : |β₂| ≤ 3) (hi₁ : i₁ ≤ 1749) (hi₂ : i₂ ≤ 1749)
    (hB : 2 ^ 1072 ≤ B) (hup : 1 / 196609 ≤ coeff α₂ i₂ s₂) (hp : p ≤ 1749)
    (hr : coeff α₁ i₁ s₁ * 2 ^ q = coeff α₂ i₂ s₂ * 3 ^ p ∨
      coeff α₁ i₁ s₁ * 3 ^ p = coeff α₂ i₂ s₂ * 2 ^ q)
    (meet : shortcutStep^[i₁] s₁ = shortcutStep^[i₂] s₂) :
    coeff α₁ i₁ s₁ = coeff α₂ i₂ s₂ := by
  have h₂ : 0 < coeff α₂ i₂ s₂ := lt_of_lt_of_le (by norm_num) hup
  have hB0 : (0 : ℚ) < B := lt_of_lt_of_le (by positivity) hB
  refine meet_coeff_eq hs₁ hs₂ hb₁ hb₂ hi₁ hi₂ hB0 (G := coeff α₂ i₂ s₂ / 111936)
    (fun hne => gap_of_ratio h₂ hp hr hne) ?_ meet
  have hG : (1 : ℚ) / 196609 / 111936 ≤ coeff α₂ i₂ s₂ / 111936 := by
    apply div_le_div_of_nonneg_right hup (by norm_num)
  calc (2 * (3 : ℚ) + 1) * (3 / 2) ^ 1749 < (1 / 196609 / 111936) * 2 ^ 1072 := scale_r600
    _ ≤ coeff α₂ i₂ s₂ / 111936 * B :=
        mul_le_mul hG hB (by positivity) (by positivity)

end CollatzConjecture.AlignedBlockNonmeet
