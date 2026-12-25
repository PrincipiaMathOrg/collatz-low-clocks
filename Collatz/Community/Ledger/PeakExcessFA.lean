import Mathlib

/-!
# Q(B) CDEA peak excess f(a) (abstract core)

`f a = 2((3/4)^a - (1/2)^a) <= 5/8` for all natural `a`, with
equality at `a = 2` (exact-verified in rational arithmetic before
drafting). Hence any quantity identified with `f a` (in
particular the stated `lim sup_d E_peak/(3/2)^s`, taken here as an
explicit hypothesis) is at most `5/8`, and
`E_peak <= (5/8)(3/2)^s` under the explicit ratio hypothesis.

Scope: the limsup identification for every fixed delta, partner
range, and uniformity in delta are explicit consumer hypotheses,
not proved here. No census/gamma/persistence claim.
-/

namespace PeakExcessFA

/-- Peak excess profile `f a = 2((3/4)^a - (1/2)^a)`. -/
noncomputable def f (a : ℕ) : ℝ :=
  2 * ((3 / 4 : ℝ) ^ a - (1 / 2 : ℝ) ^ a)

theorem f_two : f 2 = 5 / 8 := by
  unfold f; norm_num

theorem f_diff (a : ℕ) :
    f (a + 1) - f a = (1 / 2 : ℝ) ^ a - (1 / 2) * (3 / 4 : ℝ) ^ a := by
  unfold f
  rw [pow_succ, pow_succ]
  ring

/-- `f a <= 5/8` for all `a`, worst case `a = 2`. -/
theorem f_le (a : ℕ) : f a ≤ 5 / 8 := by
  match a with
  | 0 => unfold f; norm_num
  | 1 => unfold f; norm_num
  | a + 2 =>
    have key : ∀ k : ℕ, f (2 + k) ≤ 5 / 8 := by
      intro k
      induction k with
      | zero => rw [f_two]
      | succ k ih =>
        have hstep : f (2 + k + 1) ≤ f (2 + k) := by
          have hdiff := f_diff (2 + k)
          have hbound : (1 / 2 : ℝ) ^ (2 + k)
              ≤ (1 / 2) * (3 / 4 : ℝ) ^ (2 + k) := by
            have h1 : (1 / 2 : ℝ) ^ (2 + k)
                = (3 / 4 : ℝ) ^ (2 + k) * (2 / 3 : ℝ) ^ (2 + k) := by
              rw [← mul_pow]; norm_num
            have h2 : (2 / 3 : ℝ) ^ (2 + k) ≤ 4 / 9 := by
              calc (2 / 3 : ℝ) ^ (2 + k) ≤ (2 / 3 : ℝ) ^ 2 :=
                    pow_le_pow_of_le_one (by norm_num) (by norm_num)
                      (by omega)
                _ = 4 / 9 := by norm_num
            rw [h1]
            have h3 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ (2 + k) := by positivity
            nlinarith [mul_le_mul_of_nonneg_left h2 h3]
          linarith [hdiff, hbound]
        have hsum : 2 + (k + 1) = 2 + k + 1 := by ring
        rw [hsum]
        linarith [ih, hstep]
    have := key a
    have hsum : 2 + a = a + 2 := by ring
    rw [hsum] at this
    exact this

/-- Budget form: ratio bound by `f a` gives the `(5/8)(3/2)^s`
peak-excess budget. -/
theorem budget_le {Epeak : ℝ} {s a : ℕ}
    (hs : 0 < (3 / 2 : ℝ) ^ s)
    (hratio : Epeak / (3 / 2 : ℝ) ^ s ≤ f a) :
    Epeak ≤ 5 / 8 * (3 / 2 : ℝ) ^ s := by
  have h1 : Epeak ≤ f a * (3 / 2 : ℝ) ^ s :=
    (div_le_iff₀ hs).mp hratio
  have h2 : f a * (3 / 2 : ℝ) ^ s ≤ 5 / 8 * (3 / 2 : ℝ) ^ s :=
    mul_le_mul_of_nonneg_right (f_le a) hs.le
  linarith

end PeakExcessFA
