import Mathlib

/- 942a forced post-hit bits + gap5/zero arithmetic
(lean-c00162aef6e2). T is the accelerated Collatz step
(even: c/2, odd: (3c+1)/2), defined explicitly here.
Arithmetic only; Q(B)/StepOnS NOT claimed. -/

namespace PostHit942aArithmetic

def T (c : ℕ) : ℕ := if c % 2 = 0 then c / 2 else (3 * c + 1) / 2

theorem chain {c : ℕ} (hc : c % 144 = 10) :
    T c % 72 = 5 ∧ T (T c) % 108 = 8 ∧ T (T (T c)) % 54 = 4 ∧
    T (T (T (T c))) % 27 = 2 ∧
    c % 2 = 0 ∧ T c % 2 = 1 ∧ T (T c) % 2 = 0 ∧ T (T (T c)) % 2 = 0 ∧
    c % 9 = 1 ∧ T c % 9 = 5 ∧ T (T c) % 9 = 8 ∧
    T (T (T c)) % 9 = 4 ∧ T (T (T (T c))) % 9 = 2 := by
  obtain ⟨k, hk⟩ : ∃ k, c = 144 * k + 10 := ⟨c / 144, by omega⟩
  subst hk
  have h1 : T (144 * k + 10) = 72 * k + 5 := by
    unfold T; rw [if_pos (by omega)]; omega
  have h2 : T (72 * k + 5) = 108 * k + 8 := by
    unfold T; rw [if_neg (by omega)]; omega
  have h3 : T (108 * k + 8) = 54 * k + 4 := by
    unfold T; rw [if_pos (by omega)]; omega
  have h4 : T (54 * k + 4) = 27 * k + 2 := by
    unfold T; rw [if_pos (by omega)]; omega
  rw [h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega⟩ <;> omega

theorem shift_dvd {o g : ℕ} (hg : 4 ≤ g) : 144 ∣ 3 ^ (o + 2) * 2 ^ g := by
  obtain ⟨m, hm⟩ : ∃ m, g = m + 4 := ⟨g - 4, by omega⟩
  subst hm
  use 3 ^ o * 2 ^ m
  rw [pow_add, pow_add]; ring

/-- Ratio condition at j+5 is automatic from o_{j+5} = o_j + 1
together with the ratio condition at j. -/
theorem ratio_gap5 {o oj5 j : ℕ} (ho : oj5 = o + 1)
    (h : 3 ^ o < 8 * 2 ^ j) : 3 ^ oj5 < 8 * 2 ^ (j + 5) := by
  subst ho
  have hlt : 3 ^ (o + 1) < 24 * 2 ^ j := by
    rw [pow_succ']
    have := mul_lt_mul_of_pos_left h (by norm_num : 0 < 3)
    omega
  have h5 : 2 ^ (j + 5) = 32 * 2 ^ j := by rw [pow_add]; norm_num; ring
  rw [h5]
  omega

end PostHit942aArithmetic
