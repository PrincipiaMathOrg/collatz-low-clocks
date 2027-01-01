import Mathlib

/-! Tower late-term bound and D >= 2^34 arithmetic core
(delegate lean-6d520bee0b9c; source thinking-h n-26a2d1a2dc,
script audit/verify_thinking_h_tower_beta3.py).

Abstract integer formalization only; the dichotomy/subsequence
argument and the identification of these quantities with a
concrete tower purchase are paper-side.  A parity word is a
list of booleans (true = odd step, false = even step).  For a
word w with a1 odd steps and alpha even steps, wordN w is
sum over even steps of 3^(odds after) * 2^(position), defined
recursively from the left: prepending an odd step doubles
every position contribution, prepending an even step adds
3^(odd steps of the suffix) at position 0 and doubles the
rest.

Results:
(1) wordN w <= 3^a1 * (2^alpha - 1), hence wordN w <
    3^a1 * 2^alpha when alpha >= 1; and wordN w =
    2^(prefixOdds w) * m with m odd, prefixOdds w <= a1
    (the exact v2 statement: prefixOdds is the first even
    position i_min, and 2^(i_min+1) does not divide wordN w).
(2) Late-term integer inequality: a first late term
    3^r * 2^i_min <= N < 3^a1 * 2^alpha with
    r + L + i_min = a1 + alpha gives
    3^(alpha - i_min) < 2^(alpha - i_min) * 3^L,
    the integer form of alpha - i_min < c * L,
    c = log 3 / log (3/2).
(3) D >= 2^34 optimisation by cases on E, from integer
    hypotheses that are weaker than the paper's real-valued
    price bound alpha - beta > log2(729*959) + E*log2(3/2)
    and late bound a1 > alpha - c*L (c < 2.71, encoded as
    100*alpha < 100*a1 + 271*L): E >= 2, E = 1, E = 0 and
    E < 0 (f = -E, price encoded as
    3884 + 200*beta <= 200*alpha + 117*f).  Also the
    beta = 3, E = 2 corollary p1 >= 43 in the form
    alpha >= 24, L <= 2.

Named consumer: uniform DYADIC LIFT one-helper purchase
pricing / PowerHeightReduction.At. -/

namespace TowerLateTerm

/-- Number of odd steps. -/
def wordA : List Bool → ℕ
  | [] => 0
  | true :: w => wordA w + 1
  | false :: w => wordA w

/-- Number of even steps. -/
def wordAlpha : List Bool → ℕ
  | [] => 0
  | true :: w => wordAlpha w
  | false :: w => wordAlpha w + 1

/-- Sum over even steps of 3^(odds after) * 2^(position). -/
def wordN : List Bool → ℕ
  | [] => 0
  | true :: w => 2 * wordN w
  | false :: w => 2 * wordN w + 3 ^ (wordA w)

/-- Length of the initial run of odd steps: the position of
the first even step, when one exists. -/
def prefixOdds : List Bool → ℕ
  | true :: w => prefixOdds w + 1
  | _ => 0

theorem wordN_le (w : List Bool) :
    wordN w ≤ 3 ^ (wordA w) * (2 ^ (wordAlpha w) - 1) := by
  induction w with
  | nil => simp [wordN, wordAlpha]
  | cons b w ih =>
    cases b with
    | true =>
      simp only [wordN, wordA, wordAlpha]
      calc 2 * wordN w
          ≤ 2 * (3 ^ (wordA w) * (2 ^ (wordAlpha w) - 1)) := by omega
        _ = (2 * 3 ^ (wordA w)) * (2 ^ (wordAlpha w) - 1) := by ring
        _ ≤ (3 * 3 ^ (wordA w)) * (2 ^ (wordAlpha w) - 1) := by
            gcongr
            omega
        _ = 3 ^ (wordA w + 1) * (2 ^ (wordAlpha w) - 1) := by
            rw [pow_succ']
    | false =>
      simp only [wordN, wordA, wordAlpha]
      have hpos : 0 < 2 ^ (wordAlpha w) := pow_pos (by norm_num) _
      have h1 : 2 ^ (wordAlpha w + 1) - 1
          = 2 * (2 ^ (wordAlpha w) - 1) + 1 := by
        rw [pow_succ]; omega
      calc 2 * wordN w + 3 ^ (wordA w)
          ≤ 2 * (3 ^ (wordA w) * (2 ^ (wordAlpha w) - 1))
              + 3 ^ (wordA w) := by omega
        _ = 3 ^ (wordA w) * (2 * (2 ^ (wordAlpha w) - 1) + 1) := by ring
        _ = 3 ^ (wordA w) * (2 ^ (wordAlpha w + 1) - 1) := by rw [← h1]

theorem wordN_lt {w : List Bool} (hα : 1 ≤ wordAlpha w) :
    wordN w < 3 ^ (wordA w) * 2 ^ (wordAlpha w) := by
  have hle := wordN_le w
  have hpos : 0 < 2 ^ (wordAlpha w) := pow_pos (by norm_num) _
  have h3 : 0 < 3 ^ (wordA w) := pow_pos (by norm_num) _
  have hlt : 3 ^ (wordA w) * (2 ^ (wordAlpha w) - 1)
      < 3 ^ (wordA w) * 2 ^ (wordAlpha w) := by
    apply Nat.mul_lt_mul_of_pos_left _ h3
    omega
  omega

/-- Exact 2-adic valuation: wordN w = 2^(i_min) * m with m
odd, i_min <= a1, and 2^(i_min+1) does not divide wordN w. -/
theorem wordN_v2 {w : List Bool} (hα : 1 ≤ wordAlpha w) :
    ∃ m : ℕ, Odd m ∧ wordN w = 2 ^ (prefixOdds w) * m
      ∧ prefixOdds w ≤ wordA w
      ∧ ¬ 2 ^ (prefixOdds w + 1) ∣ wordN w := by
  induction w with
  | nil => simp [wordAlpha] at hα
  | cons b w ih =>
    cases b with
    | true =>
      simp only [wordAlpha] at hα
      obtain ⟨m, hm, hN, hle, _⟩ := ih hα
      refine ⟨m, hm, ?_, ?_, ?_⟩
      · simp only [wordN, prefixOdds]
        rw [hN, pow_succ']; ring
      · simp only [prefixOdds, wordA]; omega
      · intro hdvd
        obtain ⟨k, hk⟩ := hdvd
        simp only [wordN, prefixOdds] at hk
        rw [hN] at hk
        have hpos : 0 < 2 ^ (prefixOdds w + 1) := pow_pos (by norm_num) _
        have heq : m = 2 * k := by
          apply Nat.eq_of_mul_eq_mul_left hpos
          calc 2 ^ (prefixOdds w + 1) * m
              = 2 * (2 ^ (prefixOdds w) * m) := by rw [pow_succ']; ring
            _ = 2 ^ (prefixOdds w + 1) * (2 * k) := by
                rw [hk, pow_succ']; ring
        obtain ⟨j, hj⟩ := hm
        omega
    | false =>
      refine ⟨wordN (false :: w), ?_, by simp [prefixOdds], by simp [prefixOdds], ?_⟩
      · simp only [wordN]
        exact (even_two_mul _).add_odd (Odd.pow (by decide))
      · intro hdvd
        simp only [prefixOdds] at hdvd
        have hodd : Odd (wordN (false :: w)) := by
          simp only [wordN]
          exact (even_two_mul _).add_odd (Odd.pow (by decide))
        obtain ⟨j, hj⟩ := hodd
        obtain ⟨k, hk⟩ := hdvd
        omega

/-- Late-term integer inequality: the integer form of
alpha - i_min < c * L with c = log 3 / log (3/2). -/
theorem late_term {N a1 alpha i L r : ℕ}
    (hfirst : 3 ^ r * 2 ^ i ≤ N)
    (hN : N < 3 ^ a1 * 2 ^ alpha)
    (hr : r + L + i = a1 + alpha)
    (hi : i ≤ alpha) :
    3 ^ (alpha - i) < 2 ^ (alpha - i) * 3 ^ L := by
  have hmul : (3 ^ (alpha - i)) * (3 ^ a1 * 2 ^ i)
      < (2 ^ (alpha - i) * 3 ^ L) * (3 ^ a1 * 2 ^ i) := by
    have e1 : (3 ^ (alpha - i)) * (3 ^ a1 * 2 ^ i)
        = (3 ^ r * 2 ^ i) * 3 ^ L := by
      calc (3 ^ (alpha - i)) * (3 ^ a1 * 2 ^ i)
          = (3 ^ (alpha - i) * 3 ^ a1) * 2 ^ i := by ring
        _ = 3 ^ (alpha - i + a1) * 2 ^ i := by rw [pow_add]
        _ = 3 ^ (r + L) * 2 ^ i := by
            have hexp : alpha - i + a1 = r + L := by omega
            rw [hexp]
        _ = (3 ^ r * 2 ^ i) * 3 ^ L := by rw [pow_add]; ring
    have e2 : (2 ^ (alpha - i) * 3 ^ L) * (3 ^ a1 * 2 ^ i)
        = (3 ^ a1 * 2 ^ alpha) * 3 ^ L := by
      calc (2 ^ (alpha - i) * 3 ^ L) * (3 ^ a1 * 2 ^ i)
          = (3 ^ a1 * 3 ^ L) * (2 ^ (alpha - i) * 2 ^ i) := by ring
        _ = 3 ^ a1 * 3 ^ L * 2 ^ alpha := by
            have hpow : 2 ^ (alpha - i) * 2 ^ i = 2 ^ alpha := by
              rw [← pow_add, Nat.sub_add_cancel hi]
            rw [hpow]
        _ = (3 ^ a1 * 2 ^ alpha) * 3 ^ L := by ring
    rw [e1, e2]
    calc (3 ^ r * 2 ^ i) * 3 ^ L
        ≤ N * 3 ^ L := by gcongr
      _ < (3 ^ a1 * 2 ^ alpha) * 3 ^ L :=
          mul_lt_mul_of_pos_right hN (pow_pos (by norm_num) L)
  exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)

/-- Optimisation, E >= 2 case: alpha >= beta + 21 and the
integer late bound give p1 = a1 + alpha >= 34. -/
theorem p1_ge_34 {alpha beta a1 L : ℕ}
    (hL : L ≤ beta)
    (hlate : 100 * alpha < 100 * a1 + 271 * L)
    (hprice : beta + 21 ≤ alpha) :
    34 ≤ a1 + alpha := by omega

theorem d_ge_34_of_E_ge_two {alpha beta a1 L D : ℕ}
    (hL : L ≤ beta)
    (hlate : 100 * alpha < 100 * a1 + 271 * L)
    (hprice : beta + 21 ≤ alpha)
    (hD : 2 ^ (a1 + alpha) ≤ D) :
    2 ^ 34 ≤ D := by
  have h := p1_ge_34 hL hlate hprice
  calc 2 ^ 34 ≤ 2 ^ (a1 + alpha) := by gcongr
    _ ≤ D := hD

/-- Optimisation, E = 1 case: p1 >= 33 and D >= 3 * 2^p1. -/
theorem d_ge_34_of_E_eq_one {alpha beta a1 L D : ℕ}
    (hL : L ≤ beta)
    (hlate : 100 * alpha < 100 * a1 + 271 * L)
    (hprice : beta + 21 ≤ alpha)
    (hD : 3 * 2 ^ (a1 + alpha) ≤ D) :
    2 ^ 34 ≤ D := by
  have h : 33 ≤ a1 + alpha := by omega
  have hpow : 2 ^ 33 ≤ 2 ^ (a1 + alpha) := by gcongr
  calc 2 ^ 34 = 2 * 2 ^ 33 := by norm_num
    _ ≤ 3 * 2 ^ (a1 + alpha) := by omega
    _ ≤ D := hD

/-- Optimisation, E = 0 case: alpha >= beta + 20, p1 >= 31
and D >= 9 * 2^p1. -/
theorem d_ge_34_of_E_eq_zero {alpha beta a1 L D : ℕ}
    (hL : L ≤ beta)
    (hlate : 100 * alpha < 100 * a1 + 271 * L)
    (hprice : beta + 20 ≤ alpha)
    (hD : 9 * 2 ^ (a1 + alpha) ≤ D) :
    2 ^ 34 ≤ D := by
  have h : 31 ≤ a1 + alpha := by omega
  have hpow : 2 ^ 31 ≤ 2 ^ (a1 + alpha) := by gcongr
  calc 2 ^ 34 = 8 * 2 ^ 31 := by norm_num
    _ ≤ 9 * 2 ^ (a1 + alpha) := by omega
    _ ≤ D := hD

/-- Optimisation, E < 0 case: f = -E >= 1, price encoded as
3884 + 200*beta <= 200*alpha + 117*f (the integer form of
alpha - beta > log2(729*959) - 0.585*f), D >= 2^p1 * 3^(f+2).
The linear core is 2*p1 + 3*f >= 62; then 3^(f+2) supplies
the remaining power of two via 9 > 8. -/
theorem d_ge_34_of_E_neg {alpha beta a1 L f D : ℕ}
    (hL : L ≤ beta)
    (hlate : 100 * alpha < 100 * a1 + 271 * L)
    (hprice : 3884 + 200 * beta ≤ 200 * alpha + 117 * f)
    (hD : 2 ^ (a1 + alpha) * 3 ^ (f + 2) ≤ D) :
    2 ^ 34 ≤ D := by
  have hlin : 62 ≤ 2 * (a1 + alpha) + 3 * f := by omega
  have hmain : 2 ^ 34 ≤ 2 ^ (a1 + alpha) * 3 ^ (f + 2) := by
    rcases Nat.even_or_odd f with ⟨t, ht⟩ | ⟨t, ht⟩
    · -- f = t + t
      have h3 : 2 ^ (3 * t + 3) ≤ 3 ^ (f + 2) := by
        calc 2 ^ (3 * t + 3) = (2 ^ 3) ^ (t + 1) := by
              rw [← pow_mul]; congr 1
          _ ≤ (3 ^ 2) ^ (t + 1) := Nat.pow_le_pow_left (by norm_num) _
          _ = 3 ^ (f + 2) := by
              have hexp : 2 * (t + 1) = f + 2 := by omega
              rw [← pow_mul, hexp]
      have h34 : 2 ^ 34 ≤ 2 ^ (a1 + alpha) * 2 ^ (3 * t + 3) := by
        have hle : 2 ^ 34 ≤ 2 ^ (a1 + alpha + (3 * t + 3)) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        rwa [pow_add] at hle
      have hmul := Nat.mul_le_mul_left (2 ^ (a1 + alpha)) h3
      omega
    · -- f = 2 * t + 1
      have h3 : 2 ^ (3 * t + 4) ≤ 3 ^ (f + 2) := by
        have hpow : (2 ^ 3) ^ (t + 1) ≤ (3 ^ 2) ^ (t + 1) :=
          Nat.pow_le_pow_left (by norm_num) _
        calc 2 ^ (3 * t + 4) = 2 ^ 1 * (2 ^ 3) ^ (t + 1) := by
              rw [← pow_mul, ← pow_add]; congr 1; ring
          _ = 2 * (2 ^ 3) ^ (t + 1) := by norm_num
          _ ≤ 3 * (3 ^ 2) ^ (t + 1) := by omega
          _ = 3 ^ 1 * (3 ^ 2) ^ (t + 1) := by norm_num
          _ = 3 ^ (f + 2) := by
              rw [← pow_mul, ← pow_add]; congr 1; omega
      have h34 : 2 ^ 34 ≤ 2 ^ (a1 + alpha) * 2 ^ (3 * t + 4) := by
        have hle : 2 ^ 34 ≤ 2 ^ (a1 + alpha + (3 * t + 4)) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        rwa [pow_add] at hle
      have hmul := Nat.mul_le_mul_left (2 ^ (a1 + alpha)) h3
      omega
  omega

/-- Beta = 3, E = 2 corollary: alpha >= 24, L <= 2 gives
p1 = a1 + alpha >= 43. -/
theorem p1_ge_43_beta3 {alpha a1 L : ℕ}
    (hL : L ≤ 2)
    (hlate : 100 * alpha < 100 * a1 + 271 * L)
    (hprice : 24 ≤ alpha) :
    43 ≤ a1 + alpha := by omega

/-- Bridge core: 3 ^ y < 2 ^ y * 3 ^ L implies 100 * y < 271 * L,
via the exact fact 2 ^ 271 < 3 ^ 171 (no real logs). -/
theorem hundred_lt_of_late {y L : ℕ} (h : 3 ^ y < 2 ^ y * 3 ^ L) :
    100 * y < 271 * L := by
  by_contra hcon
  push_neg at hcon
  rcases Nat.eq_zero_or_pos y with hy | hy
  · subst hy
    have hL0 : L = 0 := by omega
    subst hL0
    simp at h
  · have h1 : 3 ^ (271 * y) < 2 ^ (271 * y) * 3 ^ (271 * L) := by
      calc 3 ^ (271 * y) = (3 ^ y) ^ 271 := by
            rw [← pow_mul]; congr 1; ring
        _ < (2 ^ y * 3 ^ L) ^ 271 :=
            Nat.pow_lt_pow_left h (by norm_num)
        _ = 2 ^ (271 * y) * 3 ^ (271 * L) := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
            congr 1 <;> congr 1 <;> ring
    have h2 : 2 ^ (271 * y) < 3 ^ (171 * y) := by
      calc 2 ^ (271 * y) = (2 ^ 271) ^ y := by
            rw [← pow_mul]
        _ < (3 ^ 171) ^ y :=
            Nat.pow_lt_pow_left (by decide)
              (Nat.pos_iff_ne_zero.mp hy)
        _ = 3 ^ (171 * y) := by
            rw [← pow_mul]
    have h3 : 3 ^ (171 * y) * 3 ^ (271 * L) ≤ 3 ^ (271 * y) := by
      rw [← pow_add]
      gcongr
      omega
    have h4 : 2 ^ (271 * y) * 3 ^ (271 * L)
        < 3 ^ (171 * y) * 3 ^ (271 * L) :=
      mul_lt_mul_of_pos_right h2 (pow_pos (by norm_num) _)
    omega

/-- Bridge from late_term's conclusion to the hlate hypothesis
of the D >= 2 ^ 34 cases, with i <= a1 explicit (for i = i_min
this is wordN_v2's prefixOdds <= wordA). -/
theorem hlate_of_late_term {alpha a1 i L : ℕ}
    (hi : i ≤ alpha) (hia : i ≤ a1)
    (h : 3 ^ (alpha - i) < 2 ^ (alpha - i) * 3 ^ L) :
    100 * alpha < 100 * a1 + 271 * L := by
  have hcore := hundred_lt_of_late h
  omega

end TowerLateTerm
