import Mathlib

/-!
D-trace branching core (lean-9e3d12324101, thinking-h n-88c1c1aaf3).

Defined recurrence: `Dtrace 0 = 8`; step `t -> t+1` sends odd `D`
to `3 * D` and even `D` to `D - 2 ^ t` (parity tested by `% 2 = 1`).
Proved: `Dtrace 0 = 8` (even, so `p_0 = 0`), `Dtrace 1 = 7`, and
`Dtrace t` odd for all `t >= 1`.

Lift core: for `t >= 3`, `3 ^ (2 ^ (t - 2)) = 1 + 2 ^ t + k * 2 ^ (t + 1)`,
hence multiplying an odd `D` by the lift factor gives
`D + 2 ^ t` modulo `2 ^ (t + 1)` (bit `t` flips, earlier bits
unchanged modulo `2 ^ t`).

Guard: identification of this defined recurrence / lift factor with
the route objects `D_t`, `p_t = bit_t(3^(l-45-o_t) D_t + 1)` of
n-7eae9df76c is NOT proved here; that identification, and hence the
full parity free-choice statement for the gap45 scan, remains open.
No numeric bounds; gap45 all-l closure NOT established.
-/

namespace Collatz.Community.Ledger.DtraceBranching


theorem three_pow_two_pow_succ (s : Nat) :
    ∃ k : Nat, 3 ^ (2 ^ (s + 1)) = 1 + 2 ^ (s + 3) + k * 2 ^ (s + 4) := by
  induction s with
  | zero => exact ⟨0, by norm_num⟩
  | succ s ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨2 ^ (s + 1) + k + k * 2 ^ (s + 3) + k ^ 2 * 2 ^ (s + 3), ?_⟩
    have hpow : (3 : Nat) ^ (2 ^ (s + 1 + 1)) = (3 ^ (2 ^ (s + 1))) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow, hk]
    have h1 : (2 : Nat) ^ (s + 1 + 3) = 2 * 2 ^ (s + 3) := by
      have : s + 1 + 3 = (s + 3) + 1 := by ring
      rw [this, pow_succ]
      ring
    have h2 : (2 : Nat) ^ (s + 1 + 4) = 4 * 2 ^ (s + 3) := by
      have : s + 1 + 4 = (s + 3) + 2 := by ring
      rw [this, pow_add]
      ring
    have h3 : (2 : Nat) ^ (s + 4) = 2 * 2 ^ (s + 3) := by
      have : s + 4 = (s + 3) + 1 := by ring
      rw [this, pow_succ]
      ring
    rw [h1, h2]
    have h4 : (2 : Nat) ^ (s + 3) = 4 * 2 ^ (s + 1) := by
      have : s + 3 = (s + 1) + 2 := by ring
      rw [this, pow_add]
      ring
    rw [h4]
    ring

theorem three_pow_two_pow_succ_modEq (s : Nat) :
    3 ^ (2 ^ (s + 1)) ≡ 1 + 2 ^ (s + 3) [MOD 2 ^ (s + 4)] := by
  obtain ⟨k, hk⟩ := three_pow_two_pow_succ s
  rw [hk]
  exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr ⟨k, by ring⟩)

/-- Parity read-off: a number of the lift form has odd
`(x - 1) / 2^t`, i.e. bit `t` of `x - 1` set. -/
theorem odd_div_of_lift_form {x t k : Nat}
    (hx : x = 1 + 2 ^ t + k * 2 ^ (t + 1)) :
    Odd ((x - 1) / 2 ^ t) := by
  have hpos : 0 < (2 : Nat) ^ t := pow_pos (by norm_num) t
  have h : (x - 1) / 2 ^ t = 1 + 2 * k := by
    rw [hx]
    have h1 : (1 + 2 ^ t + k * 2 ^ (t + 1)) - 1
        = (1 + 2 * k) * 2 ^ t := by
      have hsub : (1 + 2 ^ t + k * 2 ^ (t + 1)) - 1
          = 2 ^ t + k * 2 ^ (t + 1) := by omega
      rw [hsub, pow_succ]
      ring
    rw [h1, Nat.mul_div_cancel _ hpos]
  rw [h]
  exact ⟨k, by ring⟩


/-- t-form: for t >= 3, 3^(2^(t-2)) = 1 + 2^t + k * 2^(t+1). -/
theorem three_pow_lift_t_form {t : Nat} (ht : 3 <= t) :
    ∃ k : Nat, 3 ^ (2 ^ (t - 2)) = 1 + 2 ^ t + k * 2 ^ (t + 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
  obtain ⟨k, hk⟩ := three_pow_two_pow_succ s
  refine ⟨k, ?_⟩
  have e1 : s + 3 - 2 = s + 1 := by omega
  have e2 : s + 3 + 1 = s + 4 := by omega
  rw [e1, e2]
  exact hk


/-- D-trace recurrence: odd `D` triples, even `D` drops by `2 ^ t`
at step `t`. -/
def Dtrace : Nat → Int
  | 0 => 8
  | t + 1 => if Dtrace t % 2 = 1 then 3 * Dtrace t
      else Dtrace t - 2 ^ t

theorem dtrace_zero : Dtrace 0 = 8 := rfl

theorem dtrace_zero_not_odd : ¬ Odd (Dtrace 0) := by
  rw [dtrace_zero]
  rintro ⟨k, hk⟩
  omega

theorem dtrace_one : Dtrace 1 = 7 := rfl

theorem dtrace_odd_of_pos : ∀ t : Nat, 1 ≤ t → Odd (Dtrace t) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · rw [dtrace_one]
      exact ⟨3, by norm_num⟩
    · have hodd : Odd (Dtrace t) := ih ht
      have hmod : Dtrace t % 2 = 1 := by
        obtain ⟨k, hk⟩ := hodd
        rw [hk]
        omega
      show Odd (if Dtrace t % 2 = 1 then 3 * Dtrace t
        else Dtrace t - 2 ^ t)
      rw [if_pos hmod]
      obtain ⟨k, hk⟩ := hodd
      exact ⟨3 * k + 1, by rw [hk]; ring⟩

/-- Lift flip, existential form: multiplying odd `D` by
`3 ^ (2 ^ (t - 2))` adds exactly `2 ^ t` modulo `2 ^ (t + 1)`. -/
theorem lift_mul_odd {t D : Nat} (ht : 3 ≤ t) (hD : Odd D) :
    ∃ k : Nat, 3 ^ (2 ^ (t - 2)) * D = D + 2 ^ t + k * 2 ^ (t + 1) := by
  obtain ⟨k, hk⟩ := three_pow_lift_t_form ht
  obtain ⟨j, hj⟩ := hD
  refine ⟨j + k * D, ?_⟩
  rw [hk, hj]
  have hpow : (2 : Nat) ^ (t + 1) = 2 * 2 ^ t := by
    rw [pow_succ]
    ring
  rw [hpow]
  ring

/-- Earlier bits unchanged: the lift factor acts trivially
modulo `2 ^ t` on any `D`. -/
theorem lift_mul_modEq {t D : Nat} (ht : 3 ≤ t) :
    3 ^ (2 ^ (t - 2)) * D ≡ D [MOD 2 ^ t] := by
  obtain ⟨k, hk⟩ := three_pow_lift_t_form ht
  rw [hk]
  have h1 : (1 + 2 ^ t + k * 2 ^ (t + 1)) * D
      = D + (1 + 2 * k) * D * 2 ^ t := by
    have hpow : (2 : Nat) ^ (t + 1) = 2 * 2 ^ t := by
      rw [pow_succ]
      ring
    rw [hpow]
    ring
  rw [h1]
  exact Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr
    ⟨(1 + 2 * k) * D, by ring⟩)

end Collatz.Community.Ledger.DtraceBranching
