import Mathlib

/-!
[lean-b] PREP do-not-submit until lean-ba47496e22ae claimed.
Parent first-hit family + Mersenne clock arithmetic
(thinking-c n-bb85fd9cb2).  Statement hygiene vs delegate goal:
the goal omits m=6t+1 (note Theorem B) and any lower bound on m;
q=floor(7m/12)-3 is negative for m<6, so the clock bound is
stated here with explicit 6<=m and 12*(m+q+3)<=19*m (which is
what q=floor(7m/12)-3 gives), and T is not defined in the goal,
so no T-orbit claim is made here.  Arithmetic only, no Q(B).
-/

namespace CollatzConjecture.ParentFirstHitMersenneClock

/-- No earlier parent hit: c=10 mod144, e>=1, c*2^e is never
10 mod144 (it is divisible by 4; 144q+10 is not). -/
theorem parent_no_earlier_hit {c : ℤ} (hc : c % 144 = 10)
    {e : ℕ} (he : 1 ≤ e) : (c * 2 ^ e) % 144 ≠ 10 := by
  obtain ⟨m, rfl⟩ : ∃ m, e = 1 + m := ⟨e - 1, by omega⟩
  intro h
  have h4 : (4 : ℤ) ∣ c * 2 ^ (1 + m) := by
    obtain ⟨k, hk⟩ : ∃ k, c = 144 * k + 10 := ⟨c / 144, by omega⟩
    refine ⟨(72 * k + 5) * 2 ^ m, ?_⟩
    rw [hk, pow_add]
    ring
  omega

/-- First-hit r form: if 3r+1 = X with X % 54 = 4 then
r % 18 = 1 and r is odd.  (Apply with X = c*2^s.) -/
theorem first_hit_r_form {r X : ℤ} (hX : X % 54 = 4)
    (hr : 3 * r + 1 = X) : r % 18 = 1 ∧ r % 2 = 1 := by
  constructor <;> omega

/-- Mersenne numeric core: 3^12 > 2^19. -/
theorem three_pow_twelve_gt : (2 : ℕ) ^ 19 < 3 ^ 12 := by norm_num

/-- Clock exponent bound: if 12*(m+q+3) <= 19*m then
2^(m+q+3) < 3^m.  For q = floor(7m/12)-3 and m>=6 the
hypothesis holds; it is explicit here, not hidden. -/
theorem clock_pow_lt {m q : ℕ} (hq : 12 * (m + q + 3) ≤ 19 * m) :
    2 ^ (m + q + 3) < 3 ^ m := by
  have hpow : (2 ^ (m + q + 3)) ^ 12 < (3 ^ m) ^ 12 := by
    calc (2 ^ (m + q + 3)) ^ 12 = 2 ^ (12 * (m + q + 3)) := by
          rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (19 * m) := Nat.pow_le_pow_right (by norm_num) hq
      _ = (2 ^ 19) ^ m := by rw [pow_mul]
      _ < (3 ^ 12) ^ m :=
          Nat.pow_lt_pow_left three_pow_twelve_gt (by omega)
      _ = (3 ^ m) ^ 12 := by rw [← pow_mul, ← pow_mul, mul_comm 12 m]
  by_contra h
  push_neg at h
  have hle := Nat.pow_le_pow_left h 12
  omega

/-- Accelerated Collatz step (explicit; goal omits the definition). -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem T_even {n : ℕ} (h : n % 2 = 0) : T n = n / 2 := by simp [T, h]

theorem T_odd {n : ℕ} (h : n % 2 = 1) : T n = (3 * n + 1) / 2 := by simp [T, h]

/-- `T n ≥ n / 2`, integer form. -/
theorem le_two_mul_T (n : ℕ) : n ≤ 2 * T n := by
  by_cases h : n % 2 = 0
  · rw [T_even h]; omega
  · have h1 : n % 2 = 1 := by omega
    rw [T_odd h1]; omega

/-- (A) First-hit orbit: `c ≡ 10 (mod 144)`, `s ≥ 1`,
`c·2^s ≡ 4 (mod 54)`, `r = (c·2^s - 1)/3` gives `r % 18 = 1`,
`r` odd, and `T^[j] r = c·2^(s-j)` for `1 ≤ j ≤ s`. -/
theorem parent_first_hit {c s : ℕ} (hc : c % 144 = 10) (hs : 1 ≤ s)
    (h54 : (c * 2 ^ s) % 54 = 4) :
    ((c * 2 ^ s - 1) / 3) % 18 = 1 ∧ ((c * 2 ^ s - 1) / 3) % 2 = 1 ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ s →
        T^[j] ((c * 2 ^ s - 1) / 3) = c * 2 ^ (s - j) := by
  have hcpos : 0 < c * 2 ^ s := by
    have : 0 < c := by omega
    positivity
  set r := (c * 2 ^ s - 1) / 3 with hr
  have hr3 : 3 * r + 1 = c * 2 ^ s := by omega
  have hr18 : r % 18 = 1 := by omega
  have hrodd : r % 2 = 1 := by omega
  refine ⟨hr18, hrodd, ?_⟩
  intro j hj1 hjs
  obtain ⟨j', rfl⟩ : ∃ j', j = 1 + j' := ⟨j - 1, by omega⟩
  have step : ∀ i : ℕ, i ≤ s - 1 →
      T^[1 + i] r = c * 2 ^ (s - 1 - i) := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [Function.iterate_one, Nat.add_zero, Nat.sub_zero]
      rw [T_odd hrodd]
      obtain ⟨s', rfl⟩ : ∃ s', s = 1 + s' := ⟨s - 1, by omega⟩
      have hexp : c * 2 ^ (1 + s' - 1) = c * 2 ^ s' := by simp
      rw [hexp]
      have h : 3 * r + 1 = (c * 2 ^ s') * 2 := by
        rw [hr3, pow_add]; ring
      omega
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hsucc : T^[1 + (i + 1)] r = T (T^[1 + i] r) := by
        rw [show 1 + (i + 1) = (1 + i) + 1 by ring,
          Function.iterate_succ_apply']
      rw [hsucc, hprev]
      have heven : (c * 2 ^ (s - 1 - i)) % 2 = 0 := by
        obtain ⟨k, rfl⟩ : ∃ k, c = 10 + 144 * k := ⟨c / 144, by omega⟩
        have hfact : (10 + 144 * k) * 2 ^ (s - 1 - i)
            = 2 * ((5 + 72 * k) * 2 ^ (s - 1 - i)) := by ring
        rw [hfact]
        exact Nat.mul_mod_right 2 _
      rw [T_even heven]
      obtain ⟨d, hd⟩ : ∃ d, s - 1 - i = d + 1 := ⟨s - 1 - i - 1, by omega⟩
      rw [hd, pow_succ]
      have : c * (2 ^ d * 2) / 2 = c * 2 ^ d := by
        rw [← mul_assoc]; exact Nat.mul_div_cancel _ (by norm_num)
      rw [this, show s - 1 - (i + 1) = d by omega]
  have h := step j' (by omega)
  rwa [show s - (1 + j') = s - 1 - j' by omega]

/-- (B) Mersenne clock, all `m ≥ 6` (consumer `m = 6t+1`, `t ≥ 2`
included): `2^(⌊7m/12⌋-3) · (8·2^m - 6) ≤ 3^m - 1`. -/
theorem mersenne_clock {m : ℕ} (hm : 6 ≤ m) :
    2 ^ (7 * m / 12 - 3) * (8 * 2 ^ m - 6) ≤ 3 ^ m - 1 := by
  have hq3 : 3 ≤ 7 * m / 12 := by omega
  set q := 7 * m / 12 - 3 with hqdef
  have hlt : 2 ^ q * (8 * 2 ^ m - 6) < 2 ^ (m + q + 3) := by
    have h1 : 8 * 2 ^ m - 6 < 2 ^ (m + 3) := by
      rw [pow_add]
      have hpos : 0 < 2 ^ m := by positivity
      omega
    have h2 : 2 ^ q * (8 * 2 ^ m - 6) < 2 ^ q * 2 ^ (m + 3) :=
      mul_lt_mul_of_pos_left h1 (by positivity)
    rwa [← pow_add, show q + (m + 3) = m + q + 3 by ring] at h2
  have hclock : 2 ^ (m + q + 3) < 3 ^ m := by
    apply clock_pow_lt
    have hdiv : 12 * (7 * m / 12) ≤ 7 * m := Nat.mul_div_le (7 * m) 12
    omega
  omega

end CollatzConjecture.ParentFirstHitMersenneClock
