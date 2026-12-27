import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
Cutoff-free paired inverse pruning inequality and termination core
(thomasholloway, findings n-2fb415cb88; triage n-0b16f3c3b0).

For `F = 26 + 81*z`, `G = 9*F - 28`, `p = iter t F`, `q = iter t G`,
`a = oddCount t F + r`, `b = oddCount t G + r`, the scaled difference
`D = q / 3^b - 9 * p / 3^a` lies in the fixed interval
`-28 / 2^max a b - 9 / 2^a ≤ D ≤ 1 / 2^b`, with no clock or price cap.
`D ≠ 0` when `p, q` are units mod 3 and `p ≠ q`.  An odd reverse move
decreases `a + b`; a joint even reversal doubles `D` (hence its nonzero
numerator) inside the same interval, giving an explicit bound on the
number of joint even moves.  This is the soundness/termination lemma
only: the multi-million node evaluation, normalization, and any
Remaining/callback link are not claimed.
-/

namespace PairedInversePruning

/-- Shortcut Collatz step. -/
def T (x : ℕ) : ℕ := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

/-- Iterated shortcut step, recursing on the first step. -/
def iter : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => iter t (T x)

/-- Number of odd shortcut moves in `t` steps from `x`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t + 1, x => (if x % 2 = 1 then 1 else 0) + oddCount t (T x)

theorem oddCount_le (t x : ℕ) : oddCount t x ≤ t := by
  induction t generalizing x with
  | zero => simp [oddCount]
  | succ t ih =>
    have ih' := ih (x := T x)
    show (if x % 2 = 1 then 1 else 0) + oddCount t (T x) ≤ t + 1
    split <;> omega

theorem T_cast_odd {x : ℕ} (hx : x % 2 = 1) : (T x : ℚ) = (3 * x + 1) / 2 := by
  obtain ⟨k, hk⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
  subst hk
  have hT : T (2 * k + 1) = 3 * k + 2 := by
    unfold T
    simp
    omega
  rw [hT]
  push_cast
  ring

theorem T_cast_even {x : ℕ} (hx : x % 2 ≠ 1) : (T x : ℚ) = x / 2 := by
  obtain ⟨k, hk⟩ : ∃ k, x = 2 * k := ⟨x / 2, by omega⟩
  subst hk
  simp [T]

/-- Lower affine bound: no negative additive error. -/
theorem le_iter (t x : ℕ) :
    (3 : ℚ) ^ oddCount t x * x / 2 ^ t ≤ iter t x := by
  induction t generalizing x with
  | zero => simp [iter, oddCount]
  | succ t ih =>
    have h := ih (x := T x)
    have h2 : (0 : ℚ) < 2 ^ t := by positivity
    by_cases hx : x % 2 = 1
    · have hoc : oddCount (t + 1) x = oddCount t (T x) + 1 := by
        show (if x % 2 = 1 then 1 else 0) + oddCount t (T x) = oddCount t (T x) + 1
        simp [hx]
        omega
      rw [hoc]
      have hTx := T_cast_odd hx
      have h3 : (0 : ℚ) < 3 ^ oddCount t (T x) := by positivity
      show (3 : ℚ) ^ (oddCount t (T x) + 1) * x / 2 ^ (t + 1) ≤ iter t (T x)
      rw [pow_succ, pow_succ]
      have key : (3 : ℚ) ^ oddCount t (T x) * 3 * x / (2 ^ t * 2)
          ≤ (3 : ℚ) ^ oddCount t (T x) * T x / 2 ^ t := by
        rw [hTx]
        have heq : (3 : ℚ) ^ oddCount t (T x) * ((3 * x + 1) / 2) / 2 ^ t
            = (3 : ℚ) ^ oddCount t (T x) * 3 * x / (2 ^ t * 2)
              + (3 : ℚ) ^ oddCount t (T x) / (2 ^ t * 2) := by
          field_simp
          try ring
        rw [heq]
        have hpos : (0 : ℚ) ≤ (3 : ℚ) ^ oddCount t (T x) / (2 ^ t * 2) := by
          positivity
        linarith
      exact le_trans key h
    · have hoc : oddCount (t + 1) x = oddCount t (T x) := by
        show (if x % 2 = 1 then 1 else 0) + oddCount t (T x) = oddCount t (T x)
        simp [hx]
      rw [hoc]
      have hTx := T_cast_even hx
      show (3 : ℚ) ^ oddCount t (T x) * x / 2 ^ (t + 1) ≤ iter t (T x)
      rw [pow_succ]
      have key : (3 : ℚ) ^ oddCount t (T x) * x / (2 ^ t * 2)
          = (3 : ℚ) ^ oddCount t (T x) * T x / 2 ^ t := by
        rw [hTx]; ring
      rw [key]; exact h

/-- Upper affine bound: additive error at most `(3/2)^o - 1`,
written as `3^o / 2^o - 1`. -/
theorem iter_le (t x : ℕ) :
    (iter t x : ℚ) ≤ (3 : ℚ) ^ oddCount t x * x / 2 ^ t
      + (3 : ℚ) ^ oddCount t x / 2 ^ oddCount t x - 1 := by
  induction t generalizing x with
  | zero => simp [iter, oddCount]
  | succ t ih =>
    have h := ih (x := T x)
    have ho : oddCount t (T x) ≤ t := oddCount_le t (T x)
    have h3 : (0 : ℚ) < 3 ^ oddCount t (T x) := by positivity
    by_cases hx : x % 2 = 1
    · have hoc : oddCount (t + 1) x = oddCount t (T x) + 1 := by
        show (if x % 2 = 1 then 1 else 0) + oddCount t (T x) = oddCount t (T x) + 1
        simp [hx]
        omega
      rw [hoc]
      have hTx := T_cast_odd hx
      show (iter t (T x) : ℚ) ≤ (3 : ℚ) ^ (oddCount t (T x) + 1) * x / 2 ^ (t + 1)
        + (3 : ℚ) ^ (oddCount t (T x) + 1) / 2 ^ (oddCount t (T x) + 1) - 1
      -- slack: 3^o / 2^(t+1) ≤ 3^o / 2^(o+1)
      have hpow : (2 : ℚ) ^ (oddCount t (T x) + 1) ≤ 2 ^ (t + 1) := by
        apply pow_le_pow_right₀ (by norm_num)
        omega
      have hslack : (3 : ℚ) ^ oddCount t (T x) / 2 ^ (t + 1)
          ≤ (3 : ℚ) ^ oddCount t (T x) / 2 ^ (oddCount t (T x) + 1) := by
        apply div_le_div_of_nonneg_left h3.le (by positivity) hpow
      rw [hTx] at h
      have heq : (3 : ℚ) ^ (oddCount t (T x) + 1) * x / 2 ^ (t + 1)
            + (3 : ℚ) ^ (oddCount t (T x) + 1) / 2 ^ (oddCount t (T x) + 1) - 1
          = ((3 : ℚ) ^ oddCount t (T x) * ((3 * x + 1) / 2) / 2 ^ t
            + (3 : ℚ) ^ oddCount t (T x) / 2 ^ oddCount t (T x) - 1)
            + ((3 : ℚ) ^ oddCount t (T x) / 2 ^ (oddCount t (T x) + 1)
              - (3 : ℚ) ^ oddCount t (T x) / 2 ^ (t + 1)) := by
        rw [pow_succ, pow_succ, pow_succ]
        field_simp
        ring
      rw [heq]
      linarith [h, hslack]
    · have hoc : oddCount (t + 1) x = oddCount t (T x) := by
        show (if x % 2 = 1 then 1 else 0) + oddCount t (T x) = oddCount t (T x)
        simp [hx]
      rw [hoc]
      have hTx := T_cast_even hx
      show (iter t (T x) : ℚ) ≤ (3 : ℚ) ^ oddCount t (T x) * x / 2 ^ (t + 1)
        + (3 : ℚ) ^ oddCount t (T x) / 2 ^ oddCount t (T x) - 1
      rw [hTx] at h
      have heq : (3 : ℚ) ^ oddCount t (T x) * x / 2 ^ (t + 1)
          = (3 : ℚ) ^ oddCount t (T x) * (x / 2) / 2 ^ t := by
        rw [pow_succ]; ring
      rw [heq]
      linarith [h]

/-- The scaled paired difference. -/
def D (p q a b : ℕ) : ℚ := q / 3 ^ b - 9 * p / 3 ^ a

/-- Cutoff-free pruning interval for the paired inverse search. -/
theorem D_mem_interval (z t r : ℕ) :
    let F := 26 + 81 * z
    let G := 9 * F - 28
    let p := iter t F
    let q := iter t G
    let a := oddCount t F + r
    let b := oddCount t G + r
    (-28 / (2 : ℚ) ^ max a b - 9 / 2 ^ a ≤ D p q a b ∧ D p q a b ≤ 1 / 2 ^ b) := by
  intro F G p q a b
  have hF : 26 ≤ F := by simp [F]
  have hG : (G : ℚ) = 9 * F - 28 := by
    have : G + 28 = 9 * F := by simp [G, F]; omega
    have h := congrArg (fun n : ℕ => (n : ℚ)) this
    push_cast at h
    linarith
  set u := oddCount t F with hu
  set v := oddCount t G with hv
  have hu_le : u ≤ t := oddCount_le t F
  have hv_le : v ≤ t := oddCount_le t G
  have hp_lo := le_iter t F
  have hp_hi := iter_le t F
  have hq_lo := le_iter t G
  have hq_hi := iter_le t G
  -- scaled bounds
  have h3r : (0 : ℚ) < 3 ^ r := by positivity
  have h2r3r : (2 : ℚ) ^ r ≤ 3 ^ r := by
    apply pow_le_pow_left₀ (by norm_num) (by norm_num)
  have hq_scaled_hi : (q : ℚ) / 3 ^ b ≤ G / (2 ^ t * 3 ^ r) + 1 / 2 ^ b := by
    have h1 : (q : ℚ) / 3 ^ b ≤ ((3 : ℚ) ^ v * G / 2 ^ t
        + (3 : ℚ) ^ v / 2 ^ v - 1) / 3 ^ b := by
      apply div_le_div_of_nonneg_right hq_hi (by positivity)
    have h2 : ((3 : ℚ) ^ v * G / 2 ^ t + (3 : ℚ) ^ v / 2 ^ v - 1) / 3 ^ b
        ≤ G / (2 ^ t * 3 ^ r) + 1 / 2 ^ b := by
      have e1 : ((3 : ℚ) ^ v * G / 2 ^ t) / 3 ^ b = G / (2 ^ t * 3 ^ r) := by
        rw [show b = v + r from rfl, pow_add]
        field_simp [pow_add]
        try ring
      have e2 : ((3 : ℚ) ^ v / 2 ^ v) / 3 ^ b = 1 / (2 ^ v * 3 ^ r) := by
        rw [show b = v + r from rfl, pow_add]
        field_simp [pow_add]
        try ring
      have hle : (1 : ℚ) / (2 ^ v * 3 ^ r) ≤ 1 / 2 ^ b := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        rw [show b = v + r from rfl, pow_add]
        have hpos2 : (0 : ℚ) < 2 ^ v := by positivity
        nlinarith [h2r3r, hpos2]
      have hneg : (0 : ℚ) ≤ 1 / 3 ^ b := by positivity
      have hsplit : ((3 : ℚ) ^ v * G / 2 ^ t + (3 : ℚ) ^ v / 2 ^ v - 1) / 3 ^ b
          = ((3 : ℚ) ^ v * G / 2 ^ t) / 3 ^ b + ((3 : ℚ) ^ v / 2 ^ v) / 3 ^ b
            - 1 / 3 ^ b := by ring
      rw [hsplit, e1, e2]
      linarith
    exact le_trans h1 h2
  have hp_scaled_lo : 9 * F / (2 ^ t * 3 ^ r) ≤ 9 * (p : ℚ) / 3 ^ a := by
    have h1 : ((3 : ℚ) ^ u * F / 2 ^ t) / 3 ^ a ≤ (p : ℚ) / 3 ^ a := by
      apply div_le_div_of_nonneg_right hp_lo (by positivity)
    have e1 : ((3 : ℚ) ^ u * F / 2 ^ t) / 3 ^ a = F / (2 ^ t * 3 ^ r) := by
      rw [show a = u + r from rfl, pow_add]
      field_simp [pow_add]
      try ring
    have : 9 * (F / (2 ^ t * 3 ^ r)) ≤ 9 * ((p : ℚ) / 3 ^ a) := by
      linarith [h1, e1 ▸ h1]
    calc (9 : ℚ) * F / (2 ^ t * 3 ^ r) = 9 * ((F : ℚ) / (2 ^ t * 3 ^ r)) := by ring
      _ ≤ 9 * ((p : ℚ) / 3 ^ a) := this
      _ = 9 * (p : ℚ) / 3 ^ a := by ring
  have hq_scaled_lo : (G : ℚ) / (2 ^ t * 3 ^ r) ≤ (q : ℚ) / 3 ^ b := by
    have h1 : ((3 : ℚ) ^ v * G / 2 ^ t) / 3 ^ b ≤ (q : ℚ) / 3 ^ b := by
      apply div_le_div_of_nonneg_right hq_lo (by positivity)
    have e1 : ((3 : ℚ) ^ v * G / 2 ^ t) / 3 ^ b = G / (2 ^ t * 3 ^ r) := by
      rw [show b = v + r from rfl, pow_add]
      field_simp [pow_add]
      try ring
    rwa [e1] at h1
  have hp_scaled_hi : 9 * (p : ℚ) / 3 ^ a
      ≤ 9 * F / (2 ^ t * 3 ^ r) + 9 / 2 ^ a := by
    have h1 : (p : ℚ) / 3 ^ a ≤ ((3 : ℚ) ^ u * F / 2 ^ t
        + (3 : ℚ) ^ u / 2 ^ u - 1) / 3 ^ a := by
      apply div_le_div_of_nonneg_right hp_hi (by positivity)
    have e1 : ((3 : ℚ) ^ u * F / 2 ^ t) / 3 ^ a = F / (2 ^ t * 3 ^ r) := by
      rw [show a = u + r from rfl, pow_add]
      field_simp [pow_add]
      try ring
    have e2 : ((3 : ℚ) ^ u / 2 ^ u) / 3 ^ a = 1 / (2 ^ u * 3 ^ r) := by
      rw [show a = u + r from rfl, pow_add]
      field_simp [pow_add]
      try ring
    have hle : (1 : ℚ) / (2 ^ u * 3 ^ r) ≤ 1 / 2 ^ a := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      rw [show a = u + r from rfl, pow_add]
      have hpos2 : (0 : ℚ) < 2 ^ u := by positivity
      nlinarith [h2r3r, hpos2]
    have hsplit : ((3 : ℚ) ^ u * F / 2 ^ t + (3 : ℚ) ^ u / 2 ^ u - 1) / 3 ^ a
        = ((3 : ℚ) ^ u * F / 2 ^ t) / 3 ^ a + ((3 : ℚ) ^ u / 2 ^ u) / 3 ^ a
          - 1 / 3 ^ a := by ring
    have hneg : (0 : ℚ) ≤ 1 / 3 ^ a := by positivity
    have h2 : (p : ℚ) / 3 ^ a ≤ F / (2 ^ t * 3 ^ r) + 1 / 2 ^ a := by
      rw [hsplit, e1, e2] at h1
      linarith
    calc (9 : ℚ) * p / 3 ^ a = 9 * ((p : ℚ) / 3 ^ a) := by ring
      _ ≤ 9 * (F / (2 ^ t * 3 ^ r) + 1 / 2 ^ a) := by linarith
      _ = 9 * F / (2 ^ t * 3 ^ r) + 9 / 2 ^ a := by ring
  have hmax : (2 : ℚ) ^ max a b ≤ 2 ^ t * 3 ^ r := by
    have h1 : max a b ≤ t + r := by
      simp only [a, b]
      omega
    calc (2 : ℚ) ^ max a b ≤ 2 ^ (t + r) := by
          apply pow_le_pow_right₀ (by norm_num) h1
      _ = 2 ^ t * 2 ^ r := by rw [pow_add]
      _ ≤ 2 ^ t * 3 ^ r := by
          apply mul_le_mul_of_nonneg_left h2r3r (by positivity)
  have h28 : (28 : ℚ) / (2 ^ t * 3 ^ r) ≤ 28 / 2 ^ max a b := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity) hmax
  constructor
  · -- lower bound
    have hD : D p q a b ≥ G / (2 ^ t * 3 ^ r)
        - (9 * F / (2 ^ t * 3 ^ r) + 9 / 2 ^ a) := by
      unfold D; linarith [hq_scaled_lo, hp_scaled_hi]
    have heq : (G : ℚ) / (2 ^ t * 3 ^ r) - (9 * F / (2 ^ t * 3 ^ r) + 9 / 2 ^ a)
        = -28 / (2 ^ t * 3 ^ r) - 9 / 2 ^ a := by
      rw [hG]; field_simp; ring
    rw [heq] at hD
    have h28' : -28 / (2 : ℚ) ^ max a b ≤ -28 / (2 ^ t * 3 ^ r) := by
      have h := neg_le_neg h28
      rwa [← neg_div, ← neg_div] at h
    linarith [hD, h28']
  · -- upper bound
    have hD : D p q a b ≤ (G / (2 ^ t * 3 ^ r) + 1 / 2 ^ b)
        - 9 * F / (2 ^ t * 3 ^ r) := by
      unfold D; linarith [hq_scaled_hi, hp_scaled_lo]
    have heq : (G : ℚ) / (2 ^ t * 3 ^ r) + 1 / 2 ^ b - 9 * F / (2 ^ t * 3 ^ r)
        = -28 / (2 ^ t * 3 ^ r) + 1 / 2 ^ b := by
      rw [hG]; field_simp; ring
    rw [heq] at hD
    have hpos : (-28 : ℚ) / (2 ^ t * 3 ^ r) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
    linarith [hD, hpos]

/-- `D ≠ 0` for unit coordinates with `p ≠ q`: vanishing would force
`a = b + 2` and then `p = q`. -/
theorem D_ne_zero {p q a b : ℕ} (hp : ¬ 3 ∣ p) (hq : ¬ 3 ∣ q) (hpq : p ≠ q) :
    D p q a b ≠ 0 := by
  intro hD
  have hnat : q * 3 ^ a = 9 * p * 3 ^ b := by
    have h : (q : ℚ) / 3 ^ b = 9 * p / 3 ^ a := by
      unfold D at hD; linarith
    have h2 : (q : ℚ) * 3 ^ a = 9 * p * 3 ^ b := by
      field_simp at h
      linarith [h]
    push_cast at h2
    exact_mod_cast h2
  -- case analysis on a versus b + 2
  rcases lt_trichotomy a (b + 2) with hlt | heq | hgt
  · -- a < b + 2: then 3 ∣ q
    apply hq
    rcases Nat.lt_or_ge b a with hba | hab
    · -- b < a < b+2, so a = b+1 and q * 3 = 9 * p
      have : a = b + 1 := by omega
      subst this
      rw [pow_succ] at hnat
      have hcancel : (q * 3) * 3 ^ b = (9 * p) * 3 ^ b := by
        linear_combination hnat
      have : q = 3 * p := by
        have h := Nat.mul_right_cancel (pow_pos (by norm_num : (0:ℕ) < 3) b) hcancel
        omega
      rw [this]; exact dvd_mul_right 3 p
    · -- a ≤ b: q = 9 * p * 3^(b-a)
      obtain ⟨k, hk⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
      subst hk
      rw [pow_add] at hnat
      have hcancel : q * 3 ^ a = (9 * p * 3 ^ k) * 3 ^ a := by
        linear_combination hnat
      have : q = 9 * p * 3 ^ k :=
        Nat.mul_right_cancel (pow_pos (by norm_num : (0:ℕ) < 3) a) hcancel
      rw [this]
      exact ⟨3 * p * 3 ^ k, by ring⟩
  · -- a = b + 2: then q = p
    subst heq
    rw [pow_add] at hnat
    have hcancel : q * 3 ^ b = p * 3 ^ b := by
      have h9 : (q * 9) * 3 ^ b = (9 * p) * 3 ^ b := by
        linear_combination hnat
      have h := Nat.mul_right_cancel (pow_pos (by norm_num : (0:ℕ) < 3) b) h9
      omega
    have : q = p :=
      Nat.mul_right_cancel (pow_pos (by norm_num : (0:ℕ) < 3) b) hcancel
    exact hpq this.symm
  · -- a > b + 2: then 3 ∣ p
    apply hp
    obtain ⟨k, hk⟩ : ∃ k, a = b + 2 + (k + 1) := ⟨a - (b + 3), by omega⟩
    subst hk
    rw [pow_add, pow_add] at hnat
    have hcancel : (27 * (q * 3 ^ k)) * 3 ^ b = (9 * p) * 3 ^ b := by
      linear_combination hnat
    have h9 := Nat.mul_right_cancel (pow_pos (by norm_num : (0:ℕ) < 3) b) hcancel
    have : p = 3 * (q * 3 ^ k) := by omega
    rw [this]
    exact dvd_mul_right 3 _

/-- An odd reverse move on either coordinate decreases `a + b`. -/
theorem odd_move_decreases {a b : ℕ} (ha : 0 < a) :
    (a - 1) + b < a + b := by omega

/-- A joint even reversal doubles `D`, hence doubles its numerator
`q * 3^a - 9 * p * 3^b`. -/
theorem joint_even_doubles (p q a b : ℕ) :
    D (2 * p) (2 * q) a b = 2 * D p q a b := by
  unfold D
  push_cast
  ring

theorem joint_even_numerator_doubles (p q a b : ℕ) :
    (2 * q : ℤ) * 3 ^ a - 9 * (2 * p) * 3 ^ b
      = 2 * ((q : ℤ) * 3 ^ a - 9 * p * 3 ^ b) := by
  push_cast
  ring

/-- Explicit bound on joint even moves: if after `k` doublings `D` is
still in the fixed interval (same `a, b`) and `D ≠ 0`, then
`2^k ≤ 37 * 3^(a+b)`.  Together with `odd_move_decreases` this bounds
every inverse branch: odd moves decrease `a + b`, and between them only
finitely many joint even moves fit in the interval. -/
theorem even_moves_bound {p q a b k : ℕ} (hp : ¬ 3 ∣ p) (hq : ¬ 3 ∣ q)
    (hpq : p ≠ q)
    (hlo : -28 / (2 : ℚ) ^ max a b - 9 / 2 ^ a ≤ 2 ^ k * D p q a b)
    (hhi : 2 ^ k * D p q a b ≤ 1 / 2 ^ b) :
    (2 : ℚ) ^ k ≤ 37 * 3 ^ (a + b) := by
  have hD0 : D p q a b ≠ 0 := D_ne_zero hp hq hpq
  -- |D| ≥ 1 / 3^(a+b), since the numerator is a nonzero integer
  have hnum : (1 : ℚ) ≤ |(q : ℚ) * 3 ^ a - 9 * p * 3 ^ b| := by
    have hne : (q : ℤ) * 3 ^ a - 9 * p * 3 ^ b ≠ 0 := by
      intro hz
      apply hD0
      unfold D
      have hz' : (q : ℚ) * 3 ^ a = 9 * p * 3 ^ b := by
        have := congrArg (fun n : ℤ => (n : ℚ)) hz
        push_cast at this
        linarith
      field_simp
      linarith [hz']
    have h1 : 1 ≤ |(q : ℤ) * 3 ^ a - 9 * p * 3 ^ b| := Int.one_le_abs hne
    have h1q : ((1 : ℤ) : ℚ)
        ≤ |(((q : ℤ) * 3 ^ a - 9 * p * 3 ^ b : ℤ) : ℚ)| := by
      exact_mod_cast h1
    push_cast at h1q
    exact h1q
  have hDabs : (1 : ℚ) / 3 ^ (a + b) ≤ |D p q a b| := by
    have heq : D p q a b = ((q : ℚ) * 3 ^ a - 9 * p * 3 ^ b) / 3 ^ (a + b) := by
      unfold D
      field_simp [pow_add]
      ring
    have hpos : (0 : ℚ) < 3 ^ (a + b) := by positivity
    by_cases hsign : 0 ≤ (q : ℚ) * 3 ^ a - 9 * p * 3 ^ b
    · have hnum' : (1 : ℚ) ≤ (q : ℚ) * 3 ^ a - 9 * p * 3 ^ b := by
        rwa [abs_of_nonneg hsign] at hnum
      have hDnn : 0 ≤ D p q a b := by
        rw [heq]; exact div_nonneg hsign hpos.le
      rw [abs_of_nonneg hDnn, heq]
      exact div_le_div_of_nonneg_right hnum' hpos.le
    · have hsign' : (q : ℚ) * 3 ^ a - 9 * p * 3 ^ b < 0 := by linarith
      have hnum' : (q : ℚ) * 3 ^ a - 9 * p * 3 ^ b ≤ -1 := by
        rw [abs_of_neg hsign'] at hnum
        linarith
      have hDneg : D p q a b ≤ 0 := by
        rw [heq]
        apply div_nonpos_of_nonpos_of_nonneg hsign'.le hpos.le
      rw [abs_of_nonpos hDneg, heq]
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
  -- |2^k D| ≤ 37 from the interval
  have h37 : |(2 : ℚ) ^ k * D p q a b| ≤ 37 := by
    rw [abs_le]
    constructor
    · have h1 : (28 : ℚ) / 2 ^ max a b ≤ 28 := by
        rw [div_le_iff₀ (by positivity : (0:ℚ) < 2 ^ max a b)]
        have hpow : (1 : ℚ) ≤ 2 ^ max a b := one_le_pow₀ (by norm_num)
        nlinarith
      have h2 : (9 : ℚ) / 2 ^ a ≤ 9 := by
        rw [div_le_iff₀ (by positivity : (0:ℚ) < 2 ^ a)]
        have hpow : (1 : ℚ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
        nlinarith
      have h1n : (-28 : ℚ) ≤ -28 / 2 ^ max a b := by
        have h := neg_le_neg h1
        rwa [← neg_div] at h
      have h2n : (-9 : ℚ) ≤ -9 / 2 ^ a := by
        have h := neg_le_neg h2
        rwa [← neg_div] at h
      have h37lo : (-37 : ℚ) ≤ -28 / 2 ^ max a b - 9 / 2 ^ a := by
        linarith [h1n, h2n]
      linarith [h37lo, hlo]
    · have h1 : (1 : ℚ) / 2 ^ b ≤ 1 := by
        apply div_le_one_of_le₀ _ (by positivity)
        exact one_le_pow₀ (by norm_num)
      linarith
  have h2k : (0 : ℚ) < 2 ^ k := by positivity
  have h3ab : (0 : ℚ) < 3 ^ (a + b) := by positivity
  have key : (2 : ℚ) ^ k / 3 ^ (a + b) ≤ 37 := by
    calc (2 : ℚ) ^ k / 3 ^ (a + b)
        = (2 : ℚ) ^ k * (1 / 3 ^ (a + b)) := by ring
      _ ≤ (2 : ℚ) ^ k * |D p q a b| :=
          mul_le_mul_of_nonneg_left hDabs h2k.le
      _ = |(2 : ℚ) ^ k * D p q a b| := by
          by_cases hsign : 0 ≤ D p q a b
          · rw [abs_of_nonneg hsign,
              abs_of_nonneg (mul_nonneg h2k.le hsign)]
          · have hsign' : D p q a b < 0 := by linarith
            rw [abs_of_neg hsign',
              abs_of_neg (mul_neg_of_pos_of_neg h2k hsign')]
            ring
      _ ≤ 37 := h37
  have := (div_le_iff₀ h3ab).mp key
  linarith [this]

/-- Unit preservation: an odd preimage of a unit `p` (with `p % 3 = 2`)
is a unit iff it is not `5 mod 9`; rejecting the divisible-by-3
preimage keeps both coordinates units mod 3, so `D_ne_zero` applies
at every inverse node. -/
theorem odd_preimage_unit {p c : ℕ} (hc : 3 * c + 1 = 2 * p) :
    (¬ 3 ∣ c) ↔ p % 9 ≠ 5 := by
  constructor
  · intro h hp5
    apply h
    omega
  · intro h hc3
    apply h
    obtain ⟨k, hk⟩ := hc3
    omega

end PairedInversePruning
