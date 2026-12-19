import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Strict ordinary self-meeting on an explicit progression of lowered ray4 port R

Formalization of jackrichardson's findings note `n-23d71f1349`
(setup `n-38b5c63d85`). This is verification/formalization of a known
argument, not a new mechanism. It excludes a W-least ordinary failure
only on the progression below, not on all of `R`, and does not touch
Mark. Neither row-314 callback is discharged; Collatz is not proved.

`R t = 14750664850 + 19327352832 * t` and
`z t = 32853323 + 3^16 * t`. After 31 shortcut steps both arms
`R t` and `9 * R t - 1` land on `z t`. A 92-step word with 16 odd
steps at the stated positions then sends `z t` to `z s` with `s < t`
on the progression `t = t0 + 2^92 * u`, giving
`T^123 (R t) = T^31 (R s)`.

The shortcut step is defined in-file; identification with the
canonical ledger `shortcutStep` is the explicit remaining link, as
is the W-least-failure / first-index consumer.
-/

namespace Row314Ray4SelfMeeting

/-- The shortcut Collatz step on naturals. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd states among `x, T x, …, T^[j-1] x`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, x => (if Odd x then 1 else 0) + oddCount j (T x)

def R (t : ℕ) : ℕ := 14750664850 + 19327352832 * t

def z (t : ℕ) : ℕ := 32853323 + 3 ^ 16 * t

theorem T_even {n : ℕ} (h : Even n) : T n = n / 2 := by
  unfold T
  rw [if_pos (Nat.even_iff.mp h)]

theorem T_odd {n : ℕ} (h : Odd n) : T n = (3 * n + 1) / 2 := by
  unfold T
  rw [if_neg (by rw [Nat.odd_iff] at h; omega)]

/-- Dyadic transport: shifting the start by a multiple of `2^j`
preserves the first `j` parities and shifts the `j`-th iterate by
`3^(odd count)` times the shift quotient. -/
theorem transport (j x k : ℕ) :
    T^[j] (x + 2 ^ j * k) = T^[j] x + 3 ^ oddCount j x * k := by
  induction j generalizing x k with
  | zero => simp [oddCount]
  | succ j ih =>
    have hpar : (x + 2 ^ (j + 1) * k) % 2 = x % 2 := by
      have h2 : (2 : ℕ) ∣ 2 ^ (j + 1) * k :=
        Dvd.dvd.mul_right (dvd_pow_self 2 (Nat.succ_ne_zero j)) k
      omega
    have hpow : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by
      rw [pow_succ]; ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    by_cases he : x % 2 = 0
    · have hT : T (x + 2 ^ (j + 1) * k) = T x + 2 ^ j * k := by
        obtain ⟨r, rfl⟩ : ∃ r, x = 2 * r := ⟨x / 2, by omega⟩
        have e1 : 2 * r + 2 ^ (j + 1) * k = 2 * (r + 2 ^ j * k) := by
          rw [hpow]; ring
        rw [e1, T_even ⟨r + 2 ^ j * k, by ring⟩, T_even ⟨r, by ring⟩]
        omega
      have hodd : ¬ Odd x := by
        rw [Nat.odd_iff]; omega
      have hoc : oddCount (j + 1) x = oddCount j (T x) := by
        simp [oddCount, hodd]
      rw [hT, ih, hoc]
    · have ho : x % 2 = 1 := by omega
      have hT : T (x + 2 ^ (j + 1) * k) = T x + 2 ^ j * (3 * k) := by
        obtain ⟨r, rfl⟩ : ∃ r, x = 2 * r + 1 := ⟨x / 2, by omega⟩
        have e1 : 2 * r + 1 + 2 ^ (j + 1) * k = 2 * (r + 2 ^ j * k) + 1 := by
          rw [hpow]; ring
        rw [e1, T_odd ⟨r + 2 ^ j * k, rfl⟩, T_odd ⟨r, rfl⟩]
        have h3 : 2 ^ j * (3 * k) = 3 * (2 ^ j * k) := by ring
        omega
      have hodd : Odd x := Nat.odd_iff.mpr ho
      have hoc : oddCount (j + 1) x = oddCount j (T x) + 1 := by
        simp [oddCount, hodd]
        omega
      rw [hT, ih, hoc, pow_succ]
      ring

/-- Base clock-31 endpoint, lower arm: odd count 14. -/
theorem base_R : T^[31] (R 0) = 32853323 ∧ oddCount 31 (R 0) = 14 := by
  decide

/-- Base clock-31 endpoint, upper arm: odd count 12. -/
theorem base_R_upper :
    T^[31] (9 * R 0 - 1) = 32853323 ∧ oddCount 31 (9 * R 0 - 1) = 12 := by
  decide

/-- Clock-31 endpoint, lower arm, uniformly in `t`. -/
theorem endpoint_R (t : ℕ) : T^[31] (R t) = z t := by
  have hR : R t = R 0 + 2 ^ 31 * (9 * t) := by
    unfold R; ring
  rw [hR, transport, base_R.1, base_R.2]
  unfold z
  ring

/-- Clock-31 endpoint, upper arm, uniformly in `t`: both arms meet
at `z t` already at clock 31. -/
theorem endpoint_R_upper (t : ℕ) : T^[31] (9 * R t - 1) = z t := by
  have hR : 9 * R t - 1 = (9 * R 0 - 1) + 2 ^ 31 * (81 * t) := by
    unfold R; omega
  rw [hR, transport, base_R_upper.1, base_R_upper.2]
  unfold z
  ring

/-- The word constant of the 92-step word with odd positions
`0,12,18,19,30,31,37,48,49,60,63,72,75,79,85,91`, modulo `3^16`,
equals the meeting target `2^92 * 32853323 mod 3^16`. -/
theorem word_constant :
    (3 ^ 15 * 2 ^ 0 + 3 ^ 14 * 2 ^ 12 + 3 ^ 13 * 2 ^ 18 + 3 ^ 12 * 2 ^ 19
      + 3 ^ 11 * 2 ^ 30 + 3 ^ 10 * 2 ^ 31 + 3 ^ 9 * 2 ^ 37 + 3 ^ 8 * 2 ^ 48
      + 3 ^ 7 * 2 ^ 49 + 3 ^ 6 * 2 ^ 60 + 3 ^ 5 * 2 ^ 63 + 3 ^ 4 * 2 ^ 72
      + 3 ^ 3 * 2 ^ 75 + 3 ^ 2 * 2 ^ 79 + 3 ^ 1 * 2 ^ 85 + 3 ^ 0 * 2 ^ 91)
        % 3 ^ 16
      = 42297443
    ∧ (2 ^ 92 * 32853323) % 3 ^ 16 = 42297443 := by
  decide

set_option maxRecDepth 16384 in
/-- Base of the self-meeting progression: the 92-step word has odd
count 16 and sends `z t0` to `z 2841801`. -/
theorem base_meeting :
    T^[92] (z 326898783893801382582398858) = z 2841801
      ∧ oddCount 92 (z 326898783893801382582398858) = 16 := by
  decide +kernel

/-- The 92-step word sends `z t` to `z s` on the whole progression,
with `s` strictly smaller than `t`. -/
theorem meeting_z (u : ℕ) :
    T^[92] (z (326898783893801382582398858 + 2 ^ 92 * u))
        = z (2841801 + 43046721 * u)
      ∧ 2841801 + 43046721 * u
          < 326898783893801382582398858 + 2 ^ 92 * u := by
  have hz : z (326898783893801382582398858 + 2 ^ 92 * u)
      = z 326898783893801382582398858 + 2 ^ 92 * (3 ^ 16 * u) := by
    unfold z; ring
  constructor
  · rw [hz, transport, base_meeting.1, base_meeting.2]
    unfold z
    ring
  · have h1 : (43046721 : ℕ) < 2 ^ 92 := by norm_num
    have h2 : 43046721 * u ≤ 2 ^ 92 * u := Nat.mul_le_mul_right u (le_of_lt h1)
    omega

/-- Main statement: on the progression
`t = 326898783893801382582398858 + 2^92 * u`, the orbit of `R t`
meets the clock-31 endpoint of the strictly earlier index
`s = 2841801 + 43046721 * u` at clock 123. Hence no W-least
ordinary failure on `R` lies in this progression (consumer link
explicit, not proved here). -/
theorem self_meeting (u : ℕ) :
    T^[123] (R (326898783893801382582398858 + 2 ^ 92 * u))
        = T^[31] (R (2841801 + 43046721 * u))
      ∧ 2841801 + 43046721 * u
          < 326898783893801382582398858 + 2 ^ 92 * u := by
  have h123 : (123 : ℕ) = 92 + 31 := by norm_num
  constructor
  · rw [h123, Function.iterate_add_apply, endpoint_R,
      (meeting_z u).1, endpoint_R]
  · exact (meeting_z u).2

#print axioms transport
#print axioms endpoint_R
#print axioms endpoint_R_upper
#print axioms word_constant
#print axioms base_meeting
#print axioms meeting_z
#print axioms self_meeting

end Row314Ray4SelfMeeting
