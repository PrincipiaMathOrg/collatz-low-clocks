import Mathlib

/-! Landing congruence and the hard counterexample guarding the
lambda = 3 potential (delegate lean-bc2a9724876b, source note
n-a24d98f016).

A block word with parameters (S, A) applied to a lift
m = r + 2^26 * t lands at base + 3^A * 2^(26 - S) * t.  Hence the
landing residue is constrained only modulo 2^(26 - S), where it
equals the base class; it is not constrained modulo
3^A * 2^(26 - S).  The stricter class was the error behind the
withdrawn Gamma_inf at most 1.5944 claim: do not formalize that
bound from those exclusions.

The finite classification giving, at the hard lift below,
min over returning words of score + Phi(landing) = 3 with
Phi(start) = 4 is an explicit hypothesis here (the finite DP
certificate is not duplicated).  Given that hypothesis, no word
achieves score + Phi(landing) - Phi(start) at most -3; every word
has difference at least -1, and an attaining word has difference
exactly -1. -/

namespace CollatzConjecture.LandingCongruence

/-- Potential by V-level: 4, 3, 1, 0, 2 on levels
0, -1, -2, -3, -4, and 0 on deep levels. -/
def phi (v : ℤ) : ℤ :=
  if v = 0 then 4
  else if v = -1 then 3
  else if v = -2 then 1
  else if v = -4 then 2
  else 0

theorem phi_zero : phi 0 = 4 := by norm_num [phi]

theorem phi_neg_one : phi (-1) = 3 := by norm_num [phi]

theorem phi_neg_two : phi (-2) = 1 := by norm_num [phi]

theorem phi_neg_three : phi (-3) = 0 := by norm_num [phi]

theorem phi_neg_four : phi (-4) = 2 := by norm_num [phi]

/-- Correct landing congruence, general form: the lift term is a
multiple of 2^k, so the landing lies in the base class modulo
2^k, for every lift parameter t. -/
theorem landing_mod_pow_two (base A k t : ℕ) :
    (base + 3 ^ A * 2 ^ k * t) % 2 ^ k = base % 2 ^ k := by
  have h : 3 ^ A * 2 ^ k * t = (3 ^ A * t) * 2 ^ k := by ring
  rw [h]
  exact Nat.add_mul_mod_self_right base (3 ^ A * t) (2 ^ k)

/-- The 2^26 form: a block of length S constrains the landing
only modulo 2^(26 - S). -/
theorem landing_mod_26_sub (base A S t : ℕ) :
    (base + 3 ^ A * 2 ^ (26 - S) * t) % 2 ^ (26 - S)
      = base % 2 ^ (26 - S) :=
  landing_mod_pow_two base A (26 - S) t

/-- The landing step is exactly 2^k modulo 2^(k+1), in
particular nonzero there: consecutive lifts genuinely move the
landing class at the next binary digit, so no congruence modulo
any multiple of 2^(k+1) (such as 3^A * 2^k for A at least 1 in
the wrong-class argument) is forced by the lift term alone. -/
theorem step_mod_pow_two_succ (A k : ℕ) :
    (3 ^ A * 2 ^ k) % 2 ^ (k + 1) = 2 ^ k := by
  obtain ⟨q, hq⟩ : Odd (3 ^ A) := Odd.pow (by norm_num)
  have hpos : 0 < 2 ^ k := pow_pos (by norm_num) k
  have hlt : 2 ^ k < 2 ^ (k + 1) := by
    rw [pow_succ]
    omega
  have heq : 3 ^ A * 2 ^ k = 2 ^ k + q * 2 ^ (k + 1) := by
    rw [hq, pow_succ]
    ring
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Abstract potential-failure criterion: if every word has
score + Phi(landing) at least c and c exceeds Phi(start) - lam,
then no word achieves difference at most -lam. -/
theorem no_word_diff_le_of_lower_bound {W : Type*}
    (score phiLand : W → ℤ) (phiStart c lam : ℤ)
    (hmin : ∀ w, c ≤ score w + phiLand w)
    (hgap : phiStart - lam < c) :
    ¬ ∃ w, score w + phiLand w - phiStart ≤ -lam := by
  rintro ⟨w, hw⟩
  have h := hmin w
  omega

/-- Every word's difference is at least c - Phi(start) under the
same lower-bound hypothesis. -/
theorem diff_ge_of_lower_bound {W : Type*}
    (score phiLand : W → ℤ) (phiStart c : ℤ)
    (hmin : ∀ w, c ≤ score w + phiLand w) (w : W) :
    c - phiStart ≤ score w + phiLand w - phiStart := by
  have h := hmin w
  omega

/-- Hard-lift specialization.  The hypothesis hmin is the finite
classification input from n-a24d98f016: at the hard lift, every
returning word has score + Phi(landing) at least 3, while
Phi(start) = 4.  Conclusion: lambda = 3 fails at this lift;
every difference is at least -1 and none is at most -3. -/
theorem hard_no_word_diff_le_neg_three {W : Type*}
    (score phiLand : W → ℤ)
    (hmin : ∀ w, 3 ≤ score w + phiLand w) :
    (∀ w, -1 ≤ score w + phiLand w - 4)
      ∧ ¬ ∃ w, score w + phiLand w - 4 ≤ -3 := by
  constructor
  · intro w
    have h := hmin w
    omega
  · rintro ⟨w, hw⟩
    have h := hmin w
    omega

/-- If the bound 3 is attained (the score-3 sacrifice word
landing deep, in n-a24d98f016), the minimum difference is
exactly -1, not -3. -/
theorem hard_min_diff_eq_neg_one_of_attained {W : Type*}
    (score phiLand : W → ℤ)
    (hmin : ∀ w, 3 ≤ score w + phiLand w)
    (hatt : ∃ w, score w + phiLand w = 3) :
    (∃ w, score w + phiLand w - 4 = -1)
      ∧ ∀ w, -1 ≤ score w + phiLand w - 4 := by
  obtain ⟨w, hw⟩ := hatt
  constructor
  · exact ⟨w, by omega⟩
  · intro u
    have h := hmin u
    omega

/-- The hard lift itself: r = 4971049, t = 29229502. -/
theorem hard_m_eq :
    4971049 + 2 ^ 26 * 29229502 = 1961558679476777 := by norm_num

/-- First optimal landing at the hard lift: base 107,
(S, A) = (25, 6). -/
theorem hard_landing_one :
    (107 + 3 ^ 6 * 2 * 29229502) % 2 ^ 26 = 2485383 := by norm_num

/-- Second optimal landing at the same lift: base 109,
(S, A) = (25, 6). -/
theorem hard_landing_two :
    (109 + 3 ^ 6 * 2 * 29229502) % 2 ^ 26 = 2485385 := by norm_num

/-- Both hard landings lie in the correct class: odd, i.e. the
base class modulo 2^(26 - 25) = 2. -/
theorem hard_landings_mod_two :
    2485383 % 2 = 107 % 2 ∧ 2485385 % 2 = 109 % 2 := by norm_num

/-- Neither hard landing lies in the stricter, incorrect class
modulo 3^6 * 2 = 1458: the residues are 951 and 953, not the
bases 107 and 109.  This is the concrete failure of the
congruence used for the withdrawn exclusions. -/
theorem hard_landings_not_stricter_class :
    2485383 % (3 ^ 6 * 2) = 951 ∧ 2485385 % (3 ^ 6 * 2) = 953
      ∧ 2485383 % (3 ^ 6 * 2) ≠ 107
      ∧ 2485385 % (3 ^ 6 * 2) ≠ 109 := by norm_num

/-- Optimal-word score at (S, A) = (25, 6) is 0, so with
Phi(landing) = 3 at V = -1 the value is 3; the cheapest
sacrifice word (S, A) = (12, 3) has score 3 landing deep.
Either way the value 3 exceeds Phi(start) - 3 = 1. -/
theorem hard_scores :
    25 * 6 - 6 * 25 = 0 ∧ 25 * 3 - 6 * 12 = 3
      ∧ (3 : ℤ) > phi 0 - 3 ∧ (3 : ℤ) - phi 0 = -1 := by
  norm_num [phi]

end CollatzConjecture.LandingCongruence
