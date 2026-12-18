import Mathlib

/-!
Guard/tiny depth-grade elementary lemmas, for part `lean-59d4e0e4a6d1`.

Source interfaces: tcejvan19's tiny/guard first-helper bulk obstruction
(note `n-8cc5ab150a`): guard contact-1 shadow templates have
`P = q + D + 2` with `q = v2(t(v)) >= 77`, hence `P >= D + 79` and
`P >= 59` in the canonical scope; tiny canonical shadow templates have
`P = D - 3` and a grade inequality forcing depth.

Grade-constant correction (ryansandford, note `n-a8b7765b87`, credited):
the weak grade form `3^P * 196609 > 2^(P+e+1)` stated in the part goal
does not by itself force the depth lower bound (it holds at `P = e = 0`).
The forcing form is the strong inequality `196609 * 2^(P+e+1) < 3^P`,
since `log_{3/2}(196609) = 30.06...`. Both forms are recorded below;
the strong form implies the weak form and yields `P >= 31`.

Scope honesty: imported interfaces (identification of `P, q, D, e` with
the shadow template definitions, `e <= 33` from `rho < 1` in canonical
scope, grade dichotomy, counting/top-chain bounds) are explicit
hypotheses. The bulk measure bound is NOT claimed here. No row-314
callback is discharged by this file.

This file lands the previously local-only formalization reported in
`n-a8b7765b87` (ryansandford, local PASS, poller land never completed);
implementation and wording here are this worker's own.
-/

namespace CollatzConjecture.GuardTinyDepthGrade

/-- Guard contact-1: `P = q + D + 2` with `q >= 77` gives `P >= D + 79`. -/
theorem guard_contact1_ge (P q D : ℤ) (hP : P = q + D + 2) (hq : 77 ≤ q) :
    D + 79 ≤ P := by
  omega

/-- Guard contact-1, canonical consequence: with `D >= -20`, `P >= 59`. -/
theorem guard_canonical_ge (P q D : ℤ) (hP : P = q + D + 2) (hq : 77 ≤ q)
    (hD : -20 ≤ D) : 59 ≤ P := by
  omega

/-- Log bound behind the canonical scope: for `e <= 33`,
`floor(log_3 (2^e - 1)) <= 20`, since `2^33 < 3^21`
(`2^33 = 8589934592 < 10460353203 = 3^21`). -/
theorem log_three_two_pow_sub_one_le (e : ℕ) (he : e ≤ 33) :
    Nat.log 3 (2 ^ e - 1) ≤ 20 := by
  rcases Nat.eq_zero_or_pos (2 ^ e - 1) with h0 | hpos
  · simp [h0]
  · by_contra hcon
    push_neg at hcon
    have h21 : 21 ≤ Nat.log 3 (2 ^ e - 1) := hcon
    have hpow : 3 ^ 21 ≤ 3 ^ Nat.log 3 (2 ^ e - 1) :=
      Nat.pow_le_pow_right (by norm_num) h21
    have hle : 3 ^ Nat.log 3 (2 ^ e - 1) ≤ 2 ^ e - 1 :=
      Nat.pow_log_le_self 3 (Nat.ne_of_gt hpos)
    have h33 : 2 ^ e ≤ 2 ^ 33 :=
      Nat.pow_le_pow_right (by norm_num) he
    have hnum : 2 ^ 33 < 3 ^ 21 := by decide
    omega

/-- Guard contact-1, log scope: with `D >= -floor(log_3 (2^e - 1))`
and `e <= 33` (the integer consequence form of the canonical
`rho < 1` hypothesis), `P >= 59` unconditionally. -/
theorem guard_log_ge (P q D : ℤ) (e : ℕ) (hP : P = q + D + 2) (hq : 77 ≤ q)
    (he : e ≤ 33) (hD : -(Nat.log 3 (2 ^ e - 1) : ℤ) ≤ D) : 59 ≤ P := by
  have hlog := log_three_two_pow_sub_one_le e he
  have hlog' : ((Nat.log 3 (2 ^ e - 1) : ℕ) : ℤ) ≤ 20 := by
    exact_mod_cast hlog
  omega

/-- Tiny canonical depth relation: `P = D - 3`, i.e. `D = P + 3`. -/
theorem tiny_canonical (P D : ℤ) (h : P = D - 3) : D = P + 3 := by
  omega

/-- Finite bound used for the strong-grade depth consequence:
`3^P <= 196609 * 2^(P+1)` for every `P <= 30`
(worst case `P = 30`: `3^30 <= 196609 * 2^31`). -/
theorem three_pow_le_of_le_thirty (P : ℕ) (hP : P ≤ 30) :
    3 ^ P ≤ 196609 * 2 ^ (P + 1) := by
  interval_cases P <;> norm_num

/-- Strong grade, ratio form: `196609 * 2^(P+e+1) < 3^P` rewritten as
`(196609 * 2^(e+1)) * 2^P < 3^P`. -/
theorem strong_grade_ratio (P e : ℕ) (h : 196609 * 2 ^ (P + e + 1) < 3 ^ P) :
    (196609 * 2 ^ (e + 1)) * 2 ^ P < 3 ^ P := by
  have hrel : 2 ^ (P + e + 1) = 2 ^ (e + 1) * 2 ^ P := by
    rw [← pow_add]
    congr 1
    omega
  rw [hrel] at h
  calc (196609 * 2 ^ (e + 1)) * 2 ^ P
      = 196609 * (2 ^ (e + 1) * 2 ^ P) := by ring
    _ < 3 ^ P := h

/-- Strong grade implies the weak grade form stated in the part goal:
`3^P * 196609 > 2^(P+e+1)`. -/
theorem strong_grade_implies_weak (P e : ℕ)
    (h : 196609 * 2 ^ (P + e + 1) < 3 ^ P) :
    2 ^ (P + e + 1) < 3 ^ P * 196609 := by
  calc 2 ^ (P + e + 1) ≤ 196609 * 2 ^ (P + e + 1) := by
        nth_rewrite 1 [← one_mul (2 ^ (P + e + 1))]
        exact Nat.mul_le_mul_right _ (by norm_num)
    _ < 3 ^ P := h
    _ ≤ 3 ^ P * 196609 := by
        nth_rewrite 1 [← mul_one (3 ^ P)]
        exact Nat.mul_le_mul_left _ (by norm_num)

/-- Strong grade forces depth at least 31 (in fact the bound above
rules out every `P <= 30` at every `e`). -/
theorem strong_grade_ge (P e : ℕ) (h : 196609 * 2 ^ (P + e + 1) < 3 ^ P) :
    31 ≤ P := by
  by_contra hP
  push_neg at hP
  have hle30 : P ≤ 30 := by omega
  have key := three_pow_le_of_le_thirty P hle30
  have hmono : 2 ^ (P + 1) ≤ 2 ^ (P + e + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul : 196609 * 2 ^ (P + 1) ≤ 196609 * 2 ^ (P + e + 1) :=
    Nat.mul_le_mul_left _ hmono
  omega

end CollatzConjecture.GuardTinyDepthGrade
