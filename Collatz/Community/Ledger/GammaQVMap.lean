import Mathlib

/-!
Gamma/q V-map formula (0f73 slice2), exact rational core.

For a priced stage option `(s,d) ∈ {(0,1),(0,3),(1,2),(1,4)}`
(with `r ≥ 1` when `s = 1`), the slice1 stage formula is
`V' = (2/3)^q * (2^d * V - 2^s * b)` where `b = (2^d - 1) / 3^s`
and `q = r' - s`.  We prove the gamma form
`V' = 2^d * (2/3)^q * (V - gamma)` with
`gamma = 2^s * (2^d - 1) / (2^d * 3^s)`, whose values on the four
options are `1/2, 7/8, 1/2, 5/8` respectively.

We also prove `q` is the exact 3-adic exponent of `V - gamma`, in
the explicit sense `V - gamma = 3^q * (a / b)` with integers
`a, b` neither divisible by `3` (using `V' = 2^r' * u'` with
`3 ∤ u'`), and that such an exponent is unique.  Finally the
`(1,2)` and `(0,1)` options share `gamma = 1/2`, hence share `q`,
and `V'(1,2) = 2 * V'(0,1)` with `r'(1,2) = r'(0,1) + 1`.

Honest scope: the slice1 stage formula and the representation
`V' = 2^r' * u'`, `3 ∤ u'`, are explicit hypotheses.  Below/cap,
word-dominance, and the priced-stage instantiation in the actual
Collatz dynamics are not claimed here.
-/

namespace CollatzConjecture.GammaQVMap

/-- The gamma constant of a stage option `(s, d)`. -/
def gamma (s d : ℕ) : ℚ := (2 ^ s * (2 ^ d - 1)) / (2 ^ d * 3 ^ s)

theorem gamma_0_1 : gamma 0 1 = 1 / 2 := by norm_num [gamma]
theorem gamma_0_3 : gamma 0 3 = 7 / 8 := by norm_num [gamma]
theorem gamma_1_2 : gamma 1 2 = 1 / 2 := by norm_num [gamma]
theorem gamma_1_4 : gamma 1 4 = 5 / 8 := by norm_num [gamma]

/-- Exact 3-adic exponent, explicitly: `x = 3^q * (a / b)` with
neither `a` nor `b` divisible by `3`. -/
def IsExactV3 (x : ℚ) (q : ℕ) : Prop :=
  ∃ a b : ℤ, b ≠ 0 ∧ ¬ (3 : ℤ) ∣ a ∧ ¬ (3 : ℤ) ∣ b ∧
    x = 3 ^ q * (a / b : ℚ)

/-- A strictly smaller exact exponent cannot coexist with a larger one. -/
theorem IsExactV3.not_lt {x : ℚ} {q p : ℕ} (hlt : q < p)
    (hq : IsExactV3 x q) (hp : IsExactV3 x p) : False := by
  obtain ⟨a, b, hb, ha, hb3, hxq⟩ := hq
  obtain ⟨c, e, he, hc, he3, hxp⟩ := hp
  obtain ⟨k, hk⟩ : ∃ k, p = q + (k + 1) := ⟨p - q - 1, by omega⟩
  have hcross : a * e = 3 ^ (k + 1) * (c * b) := by
    have h : (3 : ℚ) ^ q * (a / b : ℚ) = 3 ^ p * (c / e : ℚ) := by
      rw [← hxq, ← hxp]
    rw [hk, pow_add, mul_assoc] at h
    have h3q : (3 : ℚ) ^ q ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2 : (a / b : ℚ) = 3 ^ (k + 1) * (c / e : ℚ) :=
      mul_left_cancel₀ h3q h
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he
    field_simp at h2
    have h3 : ((a * e : ℤ) : ℚ) = ((3 ^ (k + 1) * (c * b) : ℤ) : ℚ) := by
      push_cast
      linear_combination h2
    exact_mod_cast h3
  have hdvd : (3 : ℤ) ∣ a * e :=
    ⟨3 ^ k * (c * b), by rw [hcross, pow_succ]; ring⟩
  rcases (Prime.dvd_mul (by norm_num : Prime (3 : ℤ))).mp hdvd with h | h
  · exact ha h
  · exact he3 h

/-- The exact 3-adic exponent is unique. -/
theorem IsExactV3.unique {x : ℚ} {q p : ℕ}
    (hq : IsExactV3 x q) (hp : IsExactV3 x p) : q = p := by
  rcases lt_trichotomy q p with h | h | h
  · exact (hq.not_lt h hp).elim
  · exact h
  · exact (hp.not_lt h hq).elim

/-- Gamma form of the stage formula, for any option `(s, d)`. -/
theorem vmap_gamma_form {V V' : ℚ} {s d q : ℕ}
    (hstage : V' = (2 / 3 : ℚ) ^ q *
      (2 ^ d * V - 2 ^ s * ((2 ^ d - 1) / 3 ^ s))) :
    V' = 2 ^ d * (2 / 3 : ℚ) ^ q * (V - gamma s d) := by
  rw [hstage, gamma]
  have h2d : (2 : ℚ) ^ d ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3s : (3 : ℚ) ^ s ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

/-- `q` is the exact 3-adic exponent of `V - gamma`, given
`V' = 2^r' * u'` with `3 ∤ u'` and `q + s = r'`. -/
theorem q_is_exact_v3 {V V' : ℚ} {s d q r' : ℕ} {u' : ℤ}
    (hstage : V' = (2 / 3 : ℚ) ^ q *
      (2 ^ d * V - 2 ^ s * ((2 ^ d - 1) / 3 ^ s)))
    (hV' : V' = 2 ^ r' * u') (hu : ¬ (3 : ℤ) ∣ u') :
    IsExactV3 (V - gamma s d) q := by
  refine ⟨2 ^ r' * u', 2 ^ (d + q), ?_, ?_, ?_, ?_⟩
  · positivity
  · intro h
    rcases (Prime.dvd_mul (by norm_num : Prime (3 : ℤ))).mp h with h1 | h1
    · exact absurd h1 (by
        intro hdvd
        have : (3 : ℤ) ∣ 2 ^ r' := hdvd
        have h32 : (3 : ℤ) ∣ 2 :=
          Prime.dvd_of_dvd_pow (by norm_num : Prime (3 : ℤ)) this
        norm_num at h32)
    · exact hu h1
  · intro hdvd
    have h32 : (3 : ℤ) ∣ 2 :=
      Prime.dvd_of_dvd_pow (by norm_num : Prime (3 : ℤ)) hdvd
    norm_num at h32
  · have hform := vmap_gamma_form hstage
    have hcoef : (2 : ℚ) ^ d * (2 / 3 : ℚ) ^ q ≠ 0 := by positivity
    have hVg : V - gamma s d =
        V' / (2 ^ d * (2 / 3 : ℚ) ^ q) := by
      rw [hform]; field_simp
    rw [hVg, hV']
    field_simp
    push_cast
    rw [pow_add]
    have h23 : (2 / 3 : ℚ) ^ q * 3 ^ q = 2 ^ q := by
      rw [div_pow]; field_simp
    linear_combination (-(u' * 2 ^ r' * 2 ^ d : ℚ)) * h23

/-- The four priced options: gamma values, gamma form, and exact
exponent `q = r' - s` (as `q + s = r'`). -/
theorem priced_options {V V' : ℚ} {s d q r' r : ℕ} {u' : ℤ}
    (hopt : (s, d) = (0, 1) ∨ (s, d) = (0, 3) ∨
      (s, d) = (1, 2) ∨ (s, d) = (1, 4))
    (hr : s = 1 → 1 ≤ r)
    (hstage : V' = (2 / 3 : ℚ) ^ q *
      (2 ^ d * V - 2 ^ s * ((2 ^ d - 1) / 3 ^ s)))
    (hV' : V' = 2 ^ r' * u') (hu : ¬ (3 : ℤ) ∣ u')
    (hq : q + s = r') :
    V' = 2 ^ d * (2 / 3 : ℚ) ^ q * (V - gamma s d) ∧
    IsExactV3 (V - gamma s d) q ∧
    (gamma s d = 1 / 2 ∨ gamma s d = 7 / 8 ∨ gamma s d = 5 / 8) := by
  refine ⟨vmap_gamma_form hstage, q_is_exact_v3 hstage hV' hu, ?_⟩
  rcases hopt with h | h | h | h <;>
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. |>.mp h
      simp [gamma_0_1, gamma_0_3, gamma_1_2, gamma_1_4]

/-- `(1,2)` versus `(0,1)`: same gamma, same `q`, double `V'`,
and `r'(1,2) = r'(0,1) + 1`. -/
theorem flip_double {V V01 V12 : ℚ} {q01 q12 r01 r12 : ℕ}
    {u01 u12 : ℤ}
    (h01 : V01 = (2 / 3 : ℚ) ^ q01 *
      (2 ^ 1 * V - 2 ^ 0 * ((2 ^ 1 - 1) / 3 ^ 0)))
    (h12 : V12 = (2 / 3 : ℚ) ^ q12 *
      (2 ^ 2 * V - 2 ^ 1 * ((2 ^ 2 - 1) / 3 ^ 1)))
    (hV01 : V01 = 2 ^ r01 * u01) (hu01 : ¬ (3 : ℤ) ∣ u01)
    (hV12 : V12 = 2 ^ r12 * u12) (hu12 : ¬ (3 : ℤ) ∣ u12)
    (hq01 : q01 + 0 = r01) (hq12 : q12 + 1 = r12) :
    q12 = q01 ∧ V12 = 2 * V01 ∧ r12 = r01 + 1 := by
  have e01 := q_is_exact_v3 (s := 0) (d := 1) h01 hV01 hu01
  have e12 := q_is_exact_v3 (s := 1) (d := 2) h12 hV12 hu12
  rw [gamma_0_1] at e01
  rw [gamma_1_2] at e12
  have hq : q12 = q01 := e12.unique e01
  refine ⟨hq, ?_, by omega⟩
  rw [vmap_gamma_form h12, vmap_gamma_form h01, gamma_1_2, gamma_0_1, hq]
  norm_num
  ring

end CollatzConjecture.GammaQVMap
