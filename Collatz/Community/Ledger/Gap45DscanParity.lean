import Mathlib

/-! Gap45 D-scan parity simplification (delegate
lean-db539d02cb0e, source thinking-h n-7eae9df76c, D-dynamics
n-0eda269972, script audit/verify_thinking_h_gap45_20m.py).
The scan state is D_0 = 8; at step t, p_t = 1 (odd step) sends
D := 3 * D and increments the odd count o, while p_t = 0 (even
step) sends D := D - 2 ^ t.  The old parity read was
p_t = bit_t (3 ^ (l - 45 - o_t) * (D_t + 2 ^ t) + 1); the
simplified read is p_t = 1 iff
bit_t (3 ^ (l - 45 - o_t) * D_t + 1) = 0.  This file proves
the two reads agree, because 3 ^ k is odd, so the extra term
3 ^ k * 2 ^ t flips bit t and no lower bit.  Identification of
the old read with the greedy-decode parity of a gap45 pair
(the B_t formula of n-0eda269972), the decode link for the
O_m equation, and the exclusion scan itself are NOT proved
here.  Nothing here proves S-cover Below, persistence, or
Collatz. -/

namespace CollatzConjecture.Gap45DscanParity

/-- bit_t(x) = (x / 2^t) % 2 for natural x. -/
def bit (x t : ℕ) : ℕ := (x / 2 ^ t) % 2

theorem bit_lt_two (x t : ℕ) : bit x t < 2 := by
  unfold bit
  exact Nat.mod_lt _ (by norm_num)

/-- Adding an odd multiple of 2^t flips bit t. -/
theorem bit_add_odd_mul_pow {A N t : ℕ} (hA : Odd A) :
    bit (N + A * 2 ^ t) t = 1 - bit N t := by
  obtain ⟨s, rfl⟩ := hA
  have hpos : 0 < 2 ^ t := pow_pos (by norm_num) t
  have hdiv : (N + (2 * s + 1) * 2 ^ t) / 2 ^ t
      = N / 2 ^ t + (2 * s + 1) := by
    rw [mul_comm (2 * s + 1) (2 ^ t), Nat.add_mul_div_left N (2 * s + 1) hpos]
  unfold bit
  rw [hdiv]
  omega

/-- Parity simplification, exact form: the old read
bit_t (3^k * (D + 2^t) + 1) is the flip of the new read
bit_t (3^k * D + 1), for every k, D, t.  In the scan
k = l - 45 - o_t and D = D_t (while D_t >= 0). -/
theorem parity_simplification (k D t : ℕ) :
    bit (3 ^ k * (D + 2 ^ t) + 1) t = 1 - bit (3 ^ k * D + 1) t := by
  have hodd : Odd (3 ^ k) := Odd.pow (by decide)
  have heq : 3 ^ k * (D + 2 ^ t) + 1
      = (3 ^ k * D + 1) + 3 ^ k * 2 ^ t := by ring
  rw [heq]
  exact bit_add_odd_mul_pow hodd

/-- Hence p_t = 1 in the old read iff the new bit is 0. -/
theorem old_bit_eq_one_iff (k D t : ℕ) :
    bit (3 ^ k * (D + 2 ^ t) + 1) t = 1 ↔ bit (3 ^ k * D + 1) t = 0 := by
  rw [parity_simplification]
  have h := bit_lt_two (3 ^ k * D + 1) t
  omega

/-- Simplified parity read p_t (1 = odd step, 0 = even step). -/
def pNew (k D t : ℕ) : ℕ := if bit (3 ^ k * D + 1) t = 0 then 1 else 0

theorem pNew_eq_one_iff (k D t : ℕ) :
    pNew k D t = 1 ↔ bit (3 ^ k * D + 1) t = 0 := by
  unfold pNew
  split_ifs with h
  · simp [h]
  · simp [h]

theorem pNew_eq_old_bit (k D t : ℕ) :
    pNew k D t = bit (3 ^ k * (D + 2 ^ t) + 1) t := by
  rw [parity_simplification]
  unfold pNew
  have h := bit_lt_two (3 ^ k * D + 1) t
  split_ifs with hb
  · simp [hb]
  · omega

/-- First scan step is even: D_0 = 8 gives bit_0 (3^k * 8 + 1) = 1,
so p_0 = 0 and D_1 = 7. -/
theorem pNew_zero_initial (k : ℕ) : pNew k 8 0 = 0 := by
  have h : bit (3 ^ k * 8 + 1) 0 = 1 := by
    unfold bit
    simp only [pow_zero, Nat.div_one]
    omega
  unfold pNew
  rw [if_neg (by omega : ¬ bit (3 ^ k * 8 + 1) 0 = 0)]

/-- D-scan step over the integers (D may go negative at failure):
odd step triples D, even step subtracts 2^t. -/
def dStep (D : ℤ) (t : ℕ) (p : Bool) : ℤ :=
  if p then 3 * D else D - 2 ^ t

theorem dStep_true (D : ℤ) (t : ℕ) : dStep D t true = 3 * D := rfl

theorem dStep_false (D : ℤ) (t : ℕ) :
    dStep D t false = D - 2 ^ t := rfl

/-- Once D is odd, it stays odd at every step t >= 1, whichever
branch fires (3 * odd is odd; odd - 2^t is odd for t >= 1). -/
theorem dStep_odd {D : ℤ} {t : ℕ} (hD : Odd D) (ht : 1 ≤ t)
    (p : Bool) : Odd (dStep D t p) := by
  cases p
  · rw [dStep_false]
    apply Odd.sub_even hD
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    exact ⟨2 ^ u, by rw [pow_succ]; ring⟩
  · rw [dStep_true]
    exact Odd.mul (by decide) hD

/-- Trace of D values for a given branch sequence p. -/
def traceD (p : ℕ → Bool) : ℕ → ℤ
  | 0 => 8
  | t + 1 => dStep (traceD p t) t (p t)

/-- Odd-step count o_t for a branch sequence p. -/
def traceO (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => traceO p t + (if p t then 1 else 0)

/-- Even-step count e_t for a branch sequence p. -/
def traceE (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => traceE p t + (if p t then 0 else 1)

theorem traceO_add_traceE (p : ℕ → Bool) (t : ℕ) :
    traceO p t + traceE p t = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      show traceO p t + (if p t then 1 else 0)
          + (traceE p t + (if p t then 0 else 1)) = t + 1
      cases hp : p t <;> simp [hp] <;> omega

theorem traceD_one_even_first (p : ℕ → Bool) (hp : p 0 = false) :
    traceD p 1 = 7 := by
  show dStep (traceD p 0) 0 (p 0) = 7
  have h0 : traceD p 0 = 8 := rfl
  rw [hp, h0]
  norm_num [dStep]

end CollatzConjecture.Gap45DscanParity
