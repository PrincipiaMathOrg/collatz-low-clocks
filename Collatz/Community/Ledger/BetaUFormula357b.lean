import Mathlib

namespace CollatzConjecture.BetaUFormula357b

/-- Beta-u identity (audit n-faa536abd6): for `b = 2^i * 3^n`,
`m = i + 2n`, `u = 27a - 2b + 9`, `beta = (a + 1/3) / 2^m`,
`beta = (2/27) * (3/4)^n + u / (27 * 2^m)`. Abstract only;
reachability / C0(7) not claimed. -/
theorem beta_eq {a b u beta : ℚ} {i n m : ℕ}
    (hb : b = 2 ^ i * 3 ^ n) (hm : m = i + 2 * n)
    (hu : u = 27 * a - 2 * b + 9) (hbeta : beta = (a + 1 / 3) / 2 ^ m) :
    beta = (2 / 27) * (3 / 4) ^ n + u / (27 * 2 ^ m) := by
  have h2m : (2 : ℚ) ^ m = 2 ^ i * 4 ^ n := by
    rw [hm, pow_add, pow_mul]; norm_num
  have hpos : (0 : ℚ) < 2 ^ m := by positivity
  rw [hbeta, hu, hb, h2m]
  rw [div_pow]
  field_simp
  ring

theorem beta_ge_n0 {a b u beta : ℚ} {i m : ℕ}
    (hb : b = 2 ^ i * 3 ^ 0) (hm : m = i + 2 * 0)
    (hu : u = 27 * a - 2 * b + 9) (hbeta : beta = (a + 1 / 3) / 2 ^ m) :
    (1 / 24 ≤ beta) ↔ (-7 / 8 ≤ u / 2 ^ m) := by
  have h := beta_eq hb hm hu hbeta
  simp at h
  have hdiv : u / (27 * 2 ^ m) = (u / 2 ^ m) / 27 := by field_simp
  rw [hdiv] at h
  constructor <;> intro hh <;> linarith

theorem beta_ge_n1 {a b u beta : ℚ} {i m : ℕ}
    (hb : b = 2 ^ i * 3 ^ 1) (hm : m = i + 2 * 1)
    (hu : u = 27 * a - 2 * b + 9) (hbeta : beta = (a + 1 / 3) / 2 ^ m) :
    (1 / 24 ≤ beta) ↔ (-3 / 8 ≤ u / 2 ^ m) := by
  have h := beta_eq hb hm hu hbeta
  norm_num at h
  have hdiv : u / (27 * 2 ^ m) = (u / 2 ^ m) / 27 := by field_simp
  rw [hdiv] at h
  constructor <;> intro hh <;> linarith

theorem beta_ge_n2 {a b u beta : ℚ} {i m : ℕ}
    (hb : b = 2 ^ i * 3 ^ 2) (hm : m = i + 2 * 2)
    (hu : u = 27 * a - 2 * b + 9) (hbeta : beta = (a + 1 / 3) / 2 ^ m) :
    (1 / 24 ≤ beta) ↔ (0 ≤ u) := by
  have h := beta_eq hb hm hu hbeta
  have hpos : (0 : ℚ) < 2 ^ m := by positivity
  norm_num at h
  constructor
  · intro hh
    have : 0 ≤ u / (27 * 2 ^ m) := by linarith
    have := div_nonneg_iff.mp this
    rcases this with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact h1
    · linarith [mul_pos (show (0:ℚ) < 27 by norm_num) hpos]
  · intro hh
    have : 0 ≤ u / (27 * 2 ^ m) := by positivity
    linarith

/-- Entry reductions, transitions as explicit hypotheses. -/
theorem entry_I {beta beta_pre : ℚ} {m : ℕ}
    (h : beta = 4 * beta_pre / 3 - 4 / (9 * 2 ^ m)) :
    (1 / 24 ≤ beta) ↔ (1 / 32 + (1 / 3) * (2 : ℚ) ^ (-(m : ℤ)) ≤ beta_pre) := by
  have hpos : (0 : ℚ) < 2 ^ m := by positivity
  have hkey : (1 / 3) * (2 : ℚ) ^ (-(m : ℤ)) = 3 / 4 * (4 / (9 * 2 ^ m)) := by
    rw [zpow_neg, zpow_natCast]; field_simp; ring
  rw [hkey]
  constructor
  · intro hh; rw [h] at hh; linarith
  · intro hh; rw [h]; linarith

theorem entry_H {beta beta_pre : ℚ} {m : ℕ}
    (h : beta = beta_pre + 1 / (3 * 2 ^ m)) :
    (1 / 24 ≤ beta) ↔ (1 / 24 - 1 / (3 * 2 ^ m) ≤ beta_pre) := by
  constructor
  · intro hh; rw [h] at hh; linarith
  · intro hh; rw [h]; linarith

theorem entry_O {beta beta_pre : ℚ} {m : ℕ} {a : ℤ} (_ha : a % 4 = 3)
    (h : beta = 3 * beta_pre / 4 + 1 / (6 * 2 ^ m)) :
    (1 / 24 ≤ beta) ↔ (1 / 18 - (2 / 9) / 2 ^ m ≤ beta_pre) := by
  have hpos : (0 : ℚ) < 2 ^ m := by positivity
  have hkey : (2 / 9 : ℚ) / 2 ^ m = 4 / 3 * (1 / (6 * 2 ^ m)) := by field_simp; ring
  rw [hkey]
  constructor
  · intro hh; rw [h] at hh; linarith
  · intro hh; rw [h]; linarith

/-- A/J transitions leave beta unchanged (hypothesis form). -/
theorem entry_AJ {beta beta_pre : ℚ} (h : beta = beta_pre) :
    (1 / 24 ≤ beta) ↔ (1 / 24 ≤ beta_pre) := by rw [h]

end CollatzConjecture.BetaUFormula357b
