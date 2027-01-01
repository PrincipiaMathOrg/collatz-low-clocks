import Mathlib.Tactic

namespace EZeroParityDichotomy

/-- Parity dichotomy (n-7a1fe2c9b5): from the e=0 tuple w-formula
`w * (2^(m+s) - 3^a) = 2^s + B` with `w, B` odd, `s = 0` forces `m = 0`. -/
theorem m_eq_zero_of_s_eq_zero {a m s : ℕ} {w B : ℤ}
    (hw : Odd w) (hB : Odd B)
    (h : w * (2 ^ (m + s) - 3 ^ a) = 2 ^ s + B) (hs : s = 0) :
    m = 0 := by
  by_contra hm
  subst hs
  simp only [add_zero, pow_zero] at h
  have h2m : Even ((2 : ℤ) ^ m) :=
    even_iff_two_dvd.mpr (dvd_pow_self 2 hm)
  have h3a : Odd ((3 : ℤ) ^ a) := Odd.pow (by decide)
  have hdiff : Odd ((2 : ℤ) ^ m - 3 ^ a) := h2m.sub_odd h3a
  have hlhs : Odd (w * (2 ^ m - 3 ^ a)) := hw.mul hdiff
  have hrhs : Even (1 + B) := by
    have := hB.add_one
    rwa [add_comm] at this
  rw [h] at hlhs
  obtain ⟨k, hk⟩ := hlhs
  obtain ⟨l, hl⟩ := hrhs
  omega

/-- Equivalent form: `m ≥ 1` forces `s ≥ 1`. -/
theorem one_le_s_of_one_le_m {a m s : ℕ} {w B : ℤ}
    (hw : Odd w) (hB : Odd B)
    (h : w * (2 ^ (m + s) - 3 ^ a) = 2 ^ s + B) (hm : 1 ≤ m) :
    1 ≤ s := by
  by_contra hs
  interval_cases s
  have := m_eq_zero_of_s_eq_zero hw hB h rfl
  omega

/-- Tuple-equation form: `(3^a*w + B) * 2^q = (2^m*w - 1) * 2^p` with
`q ≤ p`, `s = p - q`, `w, B` odd, and `s = 0` forces `m = 0`. -/
theorem m_eq_zero_of_tuple {a m p q : ℕ} {w B : ℤ} (hqp : q ≤ p)
    (hw : Odd w) (hB : Odd B)
    (h : (3 ^ a * w + B) * 2 ^ q = (2 ^ m * w - 1) * 2 ^ p)
    (hs : p - q = 0) :
    m = 0 := by
  have hpq : p = q := by omega
  subst hpq
  have h2q : (2 : ℤ) ^ p ≠ 0 := by positivity
  have h' : 3 ^ a * w + B = 2 ^ m * w - 1 :=
    mul_right_cancel₀ h2q h
  have hwf : w * (2 ^ (m + 0) - 3 ^ a) = 2 ^ (0 : ℕ) + B := by
    simp only [add_zero, pow_zero]
    linarith [h']
  exact m_eq_zero_of_s_eq_zero hw hB hwf rfl

end EZeroParityDichotomy
